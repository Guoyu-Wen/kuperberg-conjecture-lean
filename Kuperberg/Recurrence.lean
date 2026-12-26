import Kuperberg.RecurrenceDivision
import Kuperberg.ShiftRows
import Kuperberg.Denominator

/-!
Sections 3 and 4. The integral remainder serves both as the numerator
of a rational coordinate, and as the remainder for the splitting test.
-/
noncomputable section
namespace DirectionSeven.Recurrence
open Polynomial Finset Falling Tail Denominator
variable {b : ℕ → ℤ} {r M L N : ℕ}

/-- Extend the support to a common interval for all shift polynomials. -/
theorem act_range (P : ℤ[X]) (x : ℤ → ℤ) (n : ℤ) (hP : P.natDegree < N) :
    act P x n = ∑ i ∈ range N, P.coeff i * x (n+i) := by
  unfold act
  apply sum_subset
  · intro i hi
    exact mem_range.mpr ((le_natDegree_of_mem_supp i hi).trans_lt hP)
  · intro i _ hi
    rw [notMem_support_iff.mp hi, zero_mul]

/-- Apply an arbitrary finite left multiplier to the given scalar relation. -/
theorem layer_zero (c : Data b r M) (A : ℕ → ℤ[X]) (hA : ∀ i, N < i → A i = 0)
    (n : ℤ) :
    ∑ i ∈ range (N+M+1), weighted b (fun z => (layer A c.R i).eval z) (n+i) = 0 := by
  let f (j k : ℕ) := (A j).eval (n+j) *
    weighted b (fun z => (c.R k).eval z) (n+j+k)
  trans ∑ i ∈ range (N+M+1), ∑ j ∈ range (i+1), f j (i-j)
  · apply sum_congr rfl
    intro i _
    rw [weighted, layer, eval_finsetSum, sum_mul]
    apply sum_congr rfl
    intro j hj
    have hi : n + i - ↑(i-j) = n+j := by have := mem_range.mp hj; omega
    have hj' : n + j + ↑(i-j) = n+i := by omega
    simp only [f, eval_mul, eval_comp, eval_sub, eval_X, eval_C, hi, hj', weighted, mul_assoc]
  rw [sum_range_diag_flip]
  apply sum_eq_zero
  intro j _
  by_cases hj : N < j
  · simp [f, hA _ hj]
  trans ∑ k ∈ range (M+1), f j k
  · symm
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    have : M < k := by rw [mem_range] at hk; omega
    simp [f, c.supp _ this, weighted]
  unfold f
  rw [← mul_sum, c.rel, mul_zero]

theorem deg_pow (c : Data b r M) (L : ℕ) : (c.Q ^ L).natDegree ≤ M*L :=
  natDegree_pow_le.trans ((Nat.mul_le_mul_left _ c.degQ).trans_eq (Nat.mul_comm _ _))

/-- Identity (10) on evaluation. The sum includes any shifted negative positions. -/
theorem residue_eval (c : Data b r M) (L : ℕ) (P : ℤ[X]) (n : ℤ) :
    act (c.Q ^ L) (weighted b (fun z => P.eval z)) n =
      ∑ i ∈ range (M*L+M+1), weighted b (fun z => (residue c L P L i).eval z) (n+i) := by
  rw [act_range _ _ _ (show (c.Q^L).natDegree < M*L+M+1 by have := deg_pow c L; omega)]
  have h := layer_zero c _ (quotient_supp c L P L) n
  simp only [residue, remnant, weighted, eval_sub, eval_mul, eval_C, sub_mul,
    sum_sub_distrib, mul_assoc] at h ⊢
  rw [h, sub_zero]

def numerator (c : Data b r M) (L j k : ℕ) : ℤ[X] :=
  fromCoeffs (M*L) (fun i => (residue c L (fall ℤ j) L i).coeff k)

theorem numerator_coeff (c : Data b r M) (L j k i : ℕ) :
    (numerator c L j k).coeff i = (residue c L (fall ℤ j) L i).coeff k := by
  apply fromCoeffs_coeff
  intro l hl
  rw [residue_supp c _ _ _ _ hl, coeff_zero]

theorem numerator_deg (c : Data b r M) (L j k : ℕ) :
    (numerator c L j k).natDegree ≤ M*L := fromCoeffs_deg _ _

theorem numerator_small (c : Data b r M) (L j k : ℕ) (hj : j < r) :
    numerator c L j k = C ((fall ℤ j).coeff k) * c.Q^L := by
  ext i
  rw [numerator_coeff, residue_small c L _ (by rw [fall_deg]; exact hj), coeff_C_mul,
    coeff_C_mul, mul_comm]

theorem numerator_eval (c : Data b r M) (L j : ℕ) (hj : j ≤ L) (n : ℤ) :
    (j.factorial : ℤ) * act (c.Q ^ L) (weighted b (fun z => Ring.choose z j)) n =
      ∑ k : Fin r, act (numerator c L j k.val) (weighted b (fun z => z^k.val)) n := by
  trans act (c.Q ^ L) (weighted b (fun z => (fall ℤ j).eval z)) n
  · unfold act
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [weighted, weighted, fall_eval]
    ring
  rw [residue_eval, Fin.sum_univ_eq_sum_range
    (fun k => act (numerator c L j k) (weighted b (fun z => z^k)) n)]
  have hbound (k : ℕ) : (numerator c L j k).natDegree < M*L+M+1 := by
    have := numerator_deg c L j k
    omega
  simp_rw [act_range _ _ _ (hbound _)]
  rw [sum_comm (s := range r)]
  apply sum_congr rfl
  intro i _
  have h := residue_low c L (fall ℤ j) (by rwa [fall_deg]) i
  rw [weighted, eval_eq_sum_range' h, sum_mul]
  apply sum_congr rfl
  intro k _
  rw [numerator_coeff, weighted, mul_assoc]

#print axioms layer_zero
#print axioms numerator_eval

/-- Eliminate for j steps, then multiply by Q an additional L-j times.
This padding makes compatibility at two truncations a polynomial identity. -/
def padded (c : Data b r M) (L j k : ℕ) : ℤ[X] :=
  c.Q ^ (L-j) * numerator c j j k

theorem padded_deg (c : Data b r M) (L j k : ℕ) (hj : j ≤ L) :
    (padded c L j k).natDegree ≤ M*L := by
  apply natDegree_mul_le.trans
  refine (Nat.add_le_add (deg_pow c _) (numerator_deg c _ _ _)).trans ?_
  rw [← Nat.mul_add, Nat.sub_add_cancel hj]

theorem padded_small (c : Data b r M) (L j k : ℕ) (hj : j ≤ L) (hr : j < r) :
    padded c L j k = C ((fall ℤ j).coeff k) * c.Q^L := by
  rw [padded, numerator_small c j j k hr, mul_left_comm, ← pow_add, Nat.sub_add_cancel hj]

theorem padded_eval (c : Data b r M) (L j : ℕ) (hj : j ≤ L) (n : ℤ) :
    (j.factorial : ℤ) * act (c.Q ^ L) (weighted b (fun z => Ring.choose z j)) n =
      ∑ k : Fin r, act (padded c L j k.val) (weighted b (fun z => z^k.val)) n := by
  have he := funext (numerator_eval c j j le_rfl)
  have h := congrArg (fun x : ℤ → ℤ => act (c.Q^(L-j)) x n) he
  rw [Shift.act_mul_seq, ← Shift.act_mul, ← pow_add, Nat.sub_add_cancel hj,
    Shift.act_sum_seq (x := fun k : Fin r =>
      act (numerator c j j k.val) (weighted b (fun z => z^k.val)))] at h
  simp only [padded, Shift.act_mul]
  exact h

def coords (c : Data b r M) (L : ℕ) (j : Fin (L+1)) (k : Fin r) : ℚ[X] :=
  C (j.val.factorial : ℚ)⁻¹ * (padded c L j.val k.val).map (Int.castRingHom ℚ)

theorem clear_iff (c : Data b r M) (d : ℕ) (j : Fin (L+1)) (k : Fin r) (i : ℕ) (z : ℤ) :
    (z : ℚ) = d * (coords c L j k).coeff i ↔
      (j.val.factorial : ℤ) * z = d * (padded c L j.val k.val).coeff i := by
  have hne : (j.val.factorial : ℚ) ≠ 0 := by exact_mod_cast j.val.factorial_ne_zero
  rw [coords, coeff_C_mul, coeff_map, mul_left_comm, eq_inv_mul_iff_mul_eq₀ hne]
  simp only [Int.coe_castRingHom]
  exact_mod_cast Iff.rfl

theorem factorial_clears (c : Data b r M) (L : ℕ) : Clears (coords c L) L.factorial := by
  intro j k i
  have h : (j.val.factorial : ℤ) ∣ (L.factorial : ℤ) := by
    exact_mod_cast Nat.factorial_dvd_factorial (Nat.le_of_lt_succ j.isLt)
  obtain ⟨z,hz⟩ := dvd_mul_of_dvd_left h ((padded c L j.val k.val).coeff i)
  exact ⟨z, (clear_iff c _ j k i z).mpr hz.symm⟩

#print axioms padded_eval
#print axioms factorial_clears

structure Pack (c : Data b r M) (L : ℕ) where
  d : ℕ
  hd : 0 < d
  U : Fin (L+1) → Fin r → ℤ[X]
  hmin : ∀ e : ℕ, 0 < e → Clears (coords c L) e → d ≤ e
  hU : ∀ j k t, ((U j k).coeff t : ℚ) = d * (coords c L j k).coeff t

theorem build (c : Data b r M) (L : ℕ) : Nonempty (Pack c L) := by
  classical
  have h : ∃ d : ℕ, 0 < d ∧ Clears (coords c L) d :=
    ⟨L.factorial, L.factorial_pos, factorial_clears c L⟩
  let d := Nat.find h
  have hd : 0 < d ∧ Clears (coords c L) d := Nat.find_spec h
  choose z hz using hd.2
  have hz' (j : Fin (L+1)) (k : Fin r) (i : ℕ) (hi : M*L < i) : z j k i = 0 := by
    have he := (clear_iff c d j k i _).mp (hz j k i)
    rw [coeff_eq_zero_of_natDegree_lt
      ((padded_deg c L _ _ (Nat.le_of_lt_succ j.isLt)).trans_lt hi), mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast j.val.factorial_ne_zero)
  refine ⟨⟨d, hd.1, fun j k => fromCoeffs (M*L) (z j k),
    fun e he hc => Nat.find_min' h ⟨he,hc⟩, ?_⟩⟩
  intro j k t
  rw [fromCoeffs_coeff (hz' j k)]
  exact hz j k t

namespace Pack
variable {c : Data b r M} (q : Pack c L)

theorem clear (j : Fin (L+1)) (k : Fin r) :
    C (j.val.factorial : ℤ) * q.U j k = C (q.d : ℤ) * padded c L j.val k.val := by
  ext i
  rw [coeff_C_mul, coeff_C_mul]
  exact (clear_iff c q.d j k i _).mp (q.hU j k i)

theorem hdeg (j : Fin (L+1)) (k : Fin r) : (q.U j k).natDegree ≤ M*L := by
  have h := congrArg natDegree (q.clear j k)
  rw [natDegree_C_mul (by exact_mod_cast j.val.factorial_ne_zero)] at h
  exact h.le.trans ((natDegree_C_mul_le _ _).trans
    (padded_deg c L _ _ (Nat.le_of_lt_succ j.isLt)))

theorem diagonal (j : Fin (L+1)) (k : Fin r) (he : j.val = k.val) :
    C (j.val.factorial : ℤ) * q.U j k = C (q.d : ℤ) * c.Q^L := by
  have hm : (fall ℤ j.val).Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hc := hm.coeff_natDegree
  rw [fall_deg] at hc
  rw [q.clear, padded_small c L _ _ (Nat.le_of_lt_succ j.isLt)
    (he.trans_lt k.isLt), ← he, hc, C_1, one_mul]

theorem upper (j : Fin (L+1)) (k : Fin r) (he : j.val < k.val) : q.U j k = 0 := by
  have h := q.clear j k
  rw [padded_small c L _ _ (Nat.le_of_lt_succ j.isLt) (he.trans k.isLt),
    coeff_eq_zero_of_natDegree_lt ((fall_deg _).trans_lt he), C_0, zero_mul, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (C_ne_zero.mpr (by exact_mod_cast j.val.factorial_ne_zero))

theorem compatible {l : ℕ} (p : Pack c l) (q : Pack c L) (hl : l ≤ L)
    (j : Fin (l+1)) (i : Fin r) :
    C (p.d : ℤ) * q.U (Fin.castLE (Nat.succ_le_succ hl) j) i =
      C (q.d : ℤ) * c.Q^(L-l) * p.U j i := by
  apply mul_left_cancel₀ (C_ne_zero.mpr (by exact_mod_cast j.val.factorial_ne_zero :
    (j.val.factorial : ℤ) ≠ 0))
  have he := q.clear (Fin.castLE (Nat.succ_le_succ hl) j) i
  simp only [Fin.val_castLE] at he
  rw [mul_left_comm, he, mul_left_comm (C (j.val.factorial : ℤ)), p.clear, padded, padded,
    show L-j.val = L-l+(l-j.val) by omega, pow_add]
  ring

#print axioms build
#print axioms compatible
#print axioms upper
#print axioms diagonal

theorem identity (j : Fin (L+1)) (n : ℤ) :
    (q.d : ℤ) * act (c.Q^L) (weighted b (fun z => Ring.choose z j.val)) n =
      ∑ k : Fin r, act (q.U j k) (weighted b (fun z => z^k.val)) n := by
  apply mul_left_cancel₀ (by exact_mod_cast j.val.factorial_ne_zero :
    (j.val.factorial : ℤ) ≠ 0)
  rw [mul_left_comm, padded_eval c L _ (Nat.le_of_lt_succ j.isLt), mul_sum, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [← Shift.act_C_mul, ← q.clear, Shift.act_C_mul]

theorem act_identity (j : Fin (L+1)) (n : ℤ) :
    act (C (q.d : ℤ) * c.Q^L) (weighted b (fun z => Ring.choose z j.val)) n =
      ∑ k : Fin r, act (q.U j k) (weighted b (fun z => z^k.val)) n := by
  rw [Shift.act_C_mul, q.identity]

/-- Transpose the final cleared row to the per-shift convention of (10). -/
def byShift (i : ℕ) : ℤ[X] :=
  fromCoeffs r (fun k => if h : k < r then (q.U (Fin.last L) ⟨k,h⟩).coeff i else 0)

theorem byShift_coeff (i k : ℕ) :
    (q.d : ℤ) * (residue c L (fall ℤ L) L i).coeff k =
      L.factorial * (q.byShift i).coeff k := by
  unfold byShift
  rw [fromCoeffs_coeff (by intro j hj; rw [dite_eq_right (by omega)])]
  split
  · rename_i hk
    have h := congrArg (fun P : ℤ[X] => P.coeff i) (q.clear (Fin.last L) ⟨k,hk⟩)
    simp only [Fin.val_last, padded, Nat.sub_self, pow_zero, one_mul,
      coeff_C_mul, numerator_coeff] at h
    exact h.symm
  · rename_i hk
    have he := residue_low c L (fall ℤ L) (fall_deg L).le i
    rw [coeff_eq_zero_of_natDegree_lt (he.trans_le (le_of_not_gt hk)), mul_zero, mul_zero]

theorem division : Nonempty (Join.Division r L q.d c.Q c.R) := by
  refine ⟨⟨quotient c L (fall ℤ L), residue c L (fall ℤ L) L, q.byShift,
    fun i => rfl, ?_, q.byShift_coeff, ?_⟩⟩
  · intro t _
    exact ⟨L-t, leadRow c L t (residue c L (fall ℤ L) t), Nat.sub_le _ _, fun i => rfl⟩
  · intro i
    rw [residue, remnant, add_sub_cancel]

#print axioms identity
#print axioms act_identity
#print axioms division

/-- Every shift of a cleared row is a valid integer column for the same
minor. The proof computes the matrix product, including negative rows. -/
theorem column {A : Matrix (Fin r × Fin N) (Fin r × Fin N) ℤ}
    {m : Fin r × Fin N → ℤ} (hA : ∀ i k, A i k = Frame.entry b k (m i))
    (hN : M*L+L ≤ N) (j : Fin (L+1)) (i : Fin L) (z : Fin r × Fin N) :
    (q.d : ℤ) ∣ A.mulVec (shifted N L (q.U j) i) z := by
  refine ⟨act (c.Q^L) (weighted b (fun t => Ring.choose t j.val)) (m z+i.val), ?_⟩
  rw [q.identity]
  change (∑ k : Fin r × Fin N, A z k * shifted N L (q.U j) i k) = _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  have hdeg' : (X^i.val * q.U j k).natDegree < N := by
    apply natDegree_mul_le.trans_lt
    rw [natDegree_X_pow]
    have := q.hdeg j k
    omega
  rw [← Join.shift_act, Shift.act_range hdeg']
  apply sum_congr rfl
  intro t _
  rw [hA, mul_comm]
  rfl

/-- The denominator lemma now has all its column hypotheses discharged. -/
theorem denominator {B : ℝ} (hL : 0 < L)
    (hA : Frame.Small b r (M*L+L) (B * (L:ℝ)^2)) :
    Real.log (q.d : ℝ) ≤ B * L := by
  obtain ⟨A,m,hm,hne,hs⟩ := hA
  exact (polynomial_denominator q.hd q.hmin q.hU
    (fun j k => Nat.add_le_add_right (q.hdeg j k) L)
    (q.column hm le_rfl) hL hne hs).2

#print axioms column
#print axioms denominator
end Pack

/-- Sections 3–5 from the scalar recurrence and the bounds for free columns.
The same d_L clears every j ≤ L and is used both here and in prime selection. -/
theorem estimates {c : Data b r M} (q : ∀ L, Pack c L)
    (hf : Frame.FrameBound b) (hi : ∀ N, Frame.Free b r N) :
    ∃ B : ℝ, (∀ L > 0, 0 < (q L).d ∧ Real.log ((q L).d : ℝ) ≤ B * L) ∧
      (c.R 0).natDegree = r ∧ c.Q.eval 0 ≠ 0 ∧ ((c.R 0).map (Int.castRingHom ℚ)).Splits := by
  obtain ⟨B,hB⟩ := Frame.small_minors hf hi M
  have hd (L : ℕ) (hL : 0 < L) : 0 < (q L).d ∧ Real.log ((q L).d : ℝ) ≤ B * L :=
    ⟨(q L).hd, (q L).denominator hL (hB L hL)⟩
  exact ⟨B,hd,Join.splitting_from_divisions (d := fun L => (q L).d)
    c.hQ c.hH (c.top 0) (c.deg 0) hd (fun n _ _ => (q n).division)⟩

#print axioms estimates
end DirectionSeven.Recurrence
