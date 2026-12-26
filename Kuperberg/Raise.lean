import Kuperberg.ShiftRows

/-! Section 7, formula (19). No modular identity is assumed for the raised rows. -/
namespace DirectionSeven.Raise
open Finset Polynomial Tail Shift

noncomputable def line (s m : ℕ) : ℤ[X] :=
  ∏ i ∈ range m, (X - C ((s:ℤ)+i))

theorem monic (s m : ℕ) : (line s m).IsMonicOfDegree m := by
  unfold line
  refine ⟨?_,monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _⟩
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]

theorem eval_line (s m : ℕ) (z : ℤ) :
    (line s m).eval z = m.factorial * Ring.choose (z-s) m := by
  have h : (line s m).eval z = (descPochhammer ℤ m).eval (z-s) := by
    rw [descPochhammer_eval_eq_prod_range, line, eval_prod]
    apply prod_congr rfl
    intro i _
    rw [eval_sub, eval_X, eval_C]
    ring
  rw [h,eval_eq_smeval,Ring.descPochhammer_eq_factorial_smul_choose,nsmul_eq_mul]

theorem integer_product (m p s : ℕ) :
    ∃ A : ℕ → ℤ, A (m+p) = (m+p).choose p ∧
      ∀ z : ℕ, Ring.choose ((z:ℤ)-s) p * Ring.choose (z:ℤ) m =
        ∑ u ∈ range (m+p+1), A u * Ring.choose (z:ℤ) u := by
  by_cases hz : m+p = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hz
    exact ⟨fun _ => 1,by simp,by simp⟩
  have hdeg := IsMonicOfDegree.natDegree_sub_lt hz ((monic 0 m).mul (monic s p))
    (monic 0 (m+p))
  let g := fun z : ℤ => Ring.choose (z-s) p * Ring.choose z m -
    ((m+p).choose p : ℤ) * Ring.choose z (m+p)
  have hfac : ((m+p).factorial : ℤ) =
      ((m+p).choose p : ℤ) * (p.factorial : ℤ) * m.factorial := by
    have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left p m)
    rw [Nat.add_sub_cancel] at hc
    exact_mod_cast hc.symm
  have hc : (m.factorial:ℤ) * p.factorial ≠ 0 := by positivity
  have hev (z : ℤ) :
      (line 0 m * line s p - line 0 (m+p)).eval z = (m.factorial:ℤ) * p.factorial * g z := by
    rw [eval_sub,eval_mul,eval_line,eval_line,eval_line,hfac]
    simp only [g,Nat.cast_zero,sub_zero]
    ring
  obtain ⟨a,ha⟩ := Shift.expand (K:=m+p-1) hc (Nat.le_pred_of_lt hdeg) hev
  refine ⟨fun u => if u=m+p then ↑((m+p).choose p) else a u,by simp,fun z => ?_⟩
  have hn := ha z
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m+p)] at hn
  rw [sum_range_succ]
  simp only [↓reduceIte]
  have hh : (∑ u ∈ range (m+p), (if u = m+p then ((m+p).choose p:ℤ) else a u) *
      Ring.choose (z:ℤ) u) = ∑ u ∈ range (m+p), a u * Ring.choose (z:ℤ) u := by
    exact sum_congr rfl fun u hu => by rw [ite_eq_right (mem_range.mp hu).ne]
  rw [hh,← hn]
  exact (sub_add_cancel _ _).symm

theorem expansion (P : ℤ[X]) (m p : ℕ) :
    ∃ A : ℕ → ℤ[X], A (m+p) = C ((m+p).choose p : ℤ) * P ∧
      (P.map (Int.castRingHom (ZMod p)) = 0 →
        ∀ u, (A u).map (Int.castRingHom (ZMod p)) = 0) ∧
      ∀ (b : ℕ → ℤ) (n : ℤ), Ring.choose n p * act P (col b m) n =
        ∑ u ∈ range (m+p+1), act (A u) (col b u) n := by
  choose a ha he using integer_product m p
  let A (u : ℕ) := ∑ i ∈ P.support, C (a i u * P.coeff i) * X^i
  refine ⟨A,?_,?_,?_⟩
  · simp only [A, ha, map_mul, mul_assoc, ← mul_sum]
    rw [← as_sum_support_C_mul_X_pow]
  · intro h u
    unfold A
    rw [Polynomial.map_sum]
    apply sum_eq_zero
    intro i _
    have e := congrArg (fun f : (ZMod p)[X] => f.coeff i) h
    simp only [coeff_map,coeff_zero] at e
    rw [Polynomial.map_mul, map_C, map_mul, e, mul_zero, C_0, zero_mul]
  · intro b n
    unfold A
    simp_rw [act_sum]
    rw [sum_comm]
    conv_lhs => rw [act, mul_sum]
    apply sum_congr rfl
    intro i _
    have hmon (u : ℕ) : act (C (a i u * P.coeff i) * X^i) (col b u) n =
        a i u * P.coeff i * col b u (n+i) := by
      rw [act_C_mul, ← mul_one (X^i : ℤ[X]), Join.shift_act, act_one]
    simp_rw [hmon]
    by_cases h : 0 ≤ n+(i:ℤ)
    · obtain ⟨z,hz⟩ := Int.eq_ofNat_of_zero_le h
      have hh := he i z
      rw [← hz,add_sub_cancel_right] at hh
      simp only [col,weighted]
      rw [← mul_assoc (Ring.choose n p),mul_comm (Ring.choose n p) (P.coeff i),
        mul_assoc (P.coeff i),← mul_assoc (Ring.choose n p),hh,sum_mul,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · simp [col,weighted,h]

#print axioms integer_product
#print axioms expansion
end DirectionSeven.Raise
