import Kuperberg.Minors

/-!
The low coefficient in (21). We only strip p from the scalar multiplying G.
Because Q is nonzero modulo p, the same p can be stripped from the short
determinant on the right, including its integer scalar. Neither denominator
is assumed to be a unit modulo p.
-/

namespace DirectionSeven.Low
open Polynomial Finset Minors

variable {r L l p K M s d e c : ℕ} {G Q A : ℤ[X]}

theorem det_degree (D : Matrix (Fin r) (Fin r) ℤ[X])
    (h : ∀ i j, (D i j).natDegree ≤ M) : D.det.natDegree ≤ r*M := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc
    _ ≤ ∑ _ : Fin r, M := sum_le_sum fun _ _ => h _ _
    _ = _ := by simp

theorem strip (hp : p.Prime) (hQ : Q.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hc : 0 < c) (hid : C (c : ℤ) * G = Q * A) :
    ∃ (b : ℕ) (R : ℤ[X]), ¬ p ∣ b ∧ R.natDegree ≤ A.natDegree ∧
      C (b : ℤ) * G = Q * R := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction c using Nat.strong_induction_on generalizing A with
  | ind c ih =>
    by_cases h : p ∣ c
    · obtain ⟨b, rfl⟩ := h
      have hb : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hc)
      rw [Nat.cast_mul, map_mul, mul_assoc] at hid
      have hdiv : C (p : ℤ) ∣ Q * A := ⟨_, hid.symm⟩
      rw [C_dvd_iff_reduction_zero, Polynomial.map_mul] at hdiv
      obtain ⟨S, hS⟩ := (C_dvd_iff_reduction_zero p A).mpr
        ((mul_eq_zero.mp hdiv).resolve_left hQ)
      have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have he : C (b : ℤ) * G = Q * S := by
        apply mul_left_cancel₀ (C_ne_zero.mpr hp')
        rw [hid, hS, mul_left_comm]
      obtain ⟨a,R,hn,hd,ha⟩ := ih b (lt_mul_of_one_lt_left hb hp.one_lt) hb he
      exact ⟨a, R, hn, by rw [hS, natDegree_C_mul hp']; exact hd, ha⟩
    · exact ⟨c, A, h, le_rfl, hid⟩

theorem factor (hp : p.Prime) (hc : 0 < c)
    (hG : G.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hQ : (Q.map (Int.castRingHom (ZMod p))).coeff 0 ≠ 0)
    (hid : C (c : ℤ) * G = Q * A) (ha : A.natDegree < s) :
    ∃ H R : (ZMod p)[X], G.map (Int.castRingHom (ZMod p)) = H*R ∧
      H.coeff 0 ≠ 0 ∧ R ≠ 0 ∧ R.natDegree < s := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  have hq : Q.map f ≠ 0 := fun h => hQ (by rw [h, coeff_zero])
  obtain ⟨b,S,hb,hd,he⟩ := strip hp hq hc hid
  have hn : (b : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff b p).mp hb
  have hm := congrArg (Polynomial.map f) he
  simp only [Polynomial.map_mul, map_C, f, Int.coe_castRingHom, Int.cast_natCast] at hm
  let H := C (b : ZMod p)⁻¹ * Q.map f
  have hfact : G.map f = H * S.map f := by
    dsimp only [H, f]
    rw [mul_assoc, ← hm, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
  refine ⟨H, S.map f, hfact, ?_, ?_, natDegree_map_le.trans_lt (hd.trans_lt ha)⟩
  · unfold H
    rw [coeff_C_mul]
    exact mul_ne_zero (inv_ne_zero hn) hQ
  · intro hz
    apply hG
    rw [hfact, hz, mul_zero]

/-- Apply the compatibility of the two levels to every selected row. -/
theorem from_rows {V : Fin (L+1) → Fin r → ℤ[X]} {W : Fin (l+1) → Fin r → ℤ[X]}
    (hp : p.Prime) (hQ : ¬ (p : ℤ) ∣ Q.eval 0) (he : 0 < e)
    (hl : l ≤ L) (h : Chosen p K (extend V)) (hj : ∀ i, h.J i < l)
    (hd : r*M*l < s) (hdeg : ∀ j k, (W j k).natDegree ≤ M*l)
    (compat : ∀ j i, C (e : ℤ) * V (Fin.castLE (Nat.succ_le_succ hl) j) i =
      C (d : ℤ) * Q^(L-l) * W j i) :
    ∃ H A : (ZMod p)[X], h.G.map (Int.castRingHom (ZMod p)) = H*A ∧
      H.coeff 0 ≠ 0 ∧ A ≠ 0 ∧ A.natDegree < s := by
  let _ : Fact p.Prime := ⟨hp⟩
  let j := fun i : Fin r => (⟨h.J i, Nat.lt_succ_of_lt (hj i)⟩ : Fin (l+1))
  let D : Matrix (Fin r) (Fin r) ℤ[X] := Matrix.of fun i => W (j i)
  let B : Matrix (Fin r) (Fin r) ℤ[X] := Matrix.of fun i => extend V (h.J i)
  have hD : D.det.natDegree ≤ r * (M*l) := det_degree _ (fun i k => hdeg (j i) k)
  have hB : B.det = C ((p : ℤ)^h.a) * h.G := h.eqn_G
  have hmat : C (e : ℤ) • B = (C (d : ℤ) * Q^(L-l)) • D := by
    apply Matrix.ext
    intro i k
    change C (e : ℤ) * extend V (h.J i) k = C (d : ℤ) * Q^(L-l) * W (j i) k
    rw [extend_le V ((hj i).le.trans hl)]
    exact compat (j i) k
  have heq := congrArg Matrix.det hmat
  rw [Matrix.det_smul, Matrix.det_smul, Fintype.card_fin, hB, mul_pow] at heq
  have hid : C ((↑(e^r * p^h.a : ℕ)) : ℤ) * h.G =
      (Q^(L-l))^r * (C ((d : ℤ)^r) * D.det) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, map_mul, map_pow, mul_assoc, heq,
      map_pow]
    ring
  have hn : ((Q.map (Int.castRingHom (ZMod p))).coeff 0) ≠ 0 := by
    rw [coeff_map, coeff_zero_eq_eval_zero]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hQ
  refine factor hp (mul_pos (pow_pos he _) (pow_pos hp.pos _)) h.nonzero ?_ hid ?_
  · rw [Polynomial.map_pow, Polynomial.map_pow, coeff_zero_eq_eval_zero, eval_pow, eval_pow,
      ← coeff_zero_eq_eval_zero]
    exact pow_ne_zero _ (pow_ne_zero _ hn)
  · rw [mul_assoc] at hd
    exact (natDegree_C_mul_le _ _).trans_lt (hD.trans_lt hd)

#print axioms det_degree
#print axioms strip
#print axioms factor
#print axioms from_rows

end DirectionSeven.Low
