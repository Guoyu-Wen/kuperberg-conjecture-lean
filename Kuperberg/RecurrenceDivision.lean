import Kuperberg.RecurrenceData
import Kuperberg.Falling

/-!
Integer pseudo-division in normal order E^i A_i(N), §§3–4.
All operations are finite. A sequence of polynomials has the shift as its
index and the position variable N as its indeterminate.
-/
noncomputable section
namespace DirectionSeven.Recurrence
open Polynomial Finset Falling

variable {b : ℕ → ℤ} {r M : ℕ}

def fromCoeffs (m : ℕ) (v : ℕ → ℤ) : ℤ[X] :=
  ∑ i ∈ range (m+1), C (v i) * X ^ i

theorem fromCoeffs_coeff {m : ℕ} {v : ℕ → ℤ} (hv : ∀ i, m < i → v i = 0)
    (i : ℕ) : (fromCoeffs m v).coeff i = v i := by
  unfold fromCoeffs
  rw [finsetSum_coeff]
  by_cases h : i ≤ m
  · rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
    · simp
    intro j _ hj
    simp [Ne.symm hj]
  · rw [hv i (by omega)]
    apply sum_eq_zero
    intro j hj
    have ne : j ≠ i := by have := mem_range.mp hj; omega
    simp [Ne.symm ne]

theorem fromCoeffs_deg (m : ℕ) (v : ℕ → ℤ) : (fromCoeffs m v).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (mem_range.mp hi))

def convolution (Q : ℤ[X]) (A : ℕ → ℤ[X]) (i : ℕ) : ℤ[X] :=
  ∑ j ∈ range (i+1), C (Q.coeff j) * A (i-j)

/-- Reindex a triangle of pairs in a left multiplication by Q(E). -/
theorem layer_conv (Q : ℤ[X]) (A R : ℕ → ℤ[X]) (n : ℕ) :
    layer (convolution Q A) R n = convolution Q (layer A R) n := by
  let f (j k : ℕ) := C (Q.coeff j) *
    ((A k).comp (X - C (↑(n-j-k) : ℤ)) * R (n-j-k))
  trans ∑ i ∈ range (n+1), ∑ j ∈ range (i+1), f j (i-j)
  · unfold layer convolution
    apply sum_congr rfl
    intro i _
    rw [Polynomial.sum_comp, sum_mul]
    apply sum_congr rfl
    intro j hj
    have he : n - j - (i-j) = n-i := by have := mem_range.mp hj; omega
    simp only [f, mul_comp, C_comp, mul_assoc, he]
  rw [sum_range_diag_flip]
  apply sum_congr rfl
  intro j hj
  have hj' : n+1-j = n-j+1 := by have := mem_range.mp hj; omega
  rw [hj', layer, mul_sum]

theorem layer_add (A B R : ℕ → ℤ[X]) (n : ℕ) :
    layer (fun i => A i + B i) R n = layer A R n + layer B R n := by
  simp only [layer, add_comp, add_mul, sum_add_distrib]

theorem conv_left (Q S P : ℤ[X]) (n : ℕ) :
    convolution Q (fun i => C (S.coeff i) * P) n = C ((Q*S).coeff n) * P := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => Q.coeff i * S.coeff j), map_sum, sum_mul]
  simp only [convolution, map_mul, mul_assoc]

theorem conv_bound (Q : ℤ[X]) (V : ℕ → ℤ[X]) (n D : ℕ)
    (h : ∀ i, (V i).natDegree ≤ D) : (convolution Q V n).natDegree ≤ D := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans (h _)

def subtractor (B : ℤ[X]) (s i : ℕ) : ℤ[X] := C (B.coeff i) * X ^ s

theorem layer_bound (c : Data b r M) (B : ℤ[X]) (s i : ℕ) :
    (layer (subtractor B s) c.R i).natDegree ≤ s + r := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  simp only [subtractor, mul_X_pow_comp, C_comp, mul_assoc]
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_mul_le.trans
  exact Nat.add_le_add (by rw [natDegree_pow, natDegree_X_sub_C, mul_one]) (c.deg _)

theorem layer_coeff (c : Data b r M) (B : ℤ[X]) (s i : ℕ) :
    (layer (subtractor B s) c.R i).coeff (s+r) = (B*c.Q).coeff i := by
  rw [layer, finsetSum_coeff, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => B.coeff j * c.Q.coeff k)]
  apply sum_congr rfl
  intro j _
  simp only [subtractor, mul_X_pow_comp, C_comp, mul_assoc, coeff_C_mul]
  rw [coeff_mul_add_eq_of_natDegree_le (by rw [natDegree_pow, natDegree_X_sub_C, mul_one]) (c.deg _), c.top]
  have h : ((X - C (↑(i-j) : ℤ)) ^ s).coeff s = 1 := by
    have he := (monic_X_sub_C (↑(i-j) : ℤ)).pow s
    simpa only [natDegree_pow, natDegree_X_sub_C, mul_one] using he.coeff_natDegree
  rw [h, one_mul]

/-- The highest coefficient of QV - B N^s R vanishes formally. -/
theorem cancel_top (c : Data b r M) (V : ℕ → ℤ[X]) (B : ℤ[X]) (s i : ℕ)
    (hB : ∀ j, B.coeff j = (V j).coeff (s+r)) :
    (convolution c.Q V i - layer (subtractor B s) c.R i).coeff (s+r) = 0 := by
  rw [coeff_sub, layer_coeff, mul_comm B, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => c.Q.coeff j * B.coeff k), sub_eq_zero]
  simp only [convolution, finsetSum_coeff, coeff_C_mul, hB]

#print axioms cancel_top

/-- Remainder at step t, in terms of the accumulated quotient A. -/
def remnant (c : Data b r M) (P : ℤ[X]) (t : ℕ) (A : ℕ → ℤ[X]) (i : ℕ) :=
  C ((c.Q ^ t).coeff i) * P - layer A c.R i

theorem remnant_step (c : Data b r M) (P : ℤ[X]) (t : ℕ) (A : ℕ → ℤ[X])
    (B : ℤ[X]) (s i : ℕ) :
    remnant c P (t+1) (fun j => convolution c.Q A j + subtractor B s j) i =
      convolution c.Q (remnant c P t A) i - layer (subtractor B s) c.R i := by
  unfold remnant
  rw [layer_add, layer_conv, pow_succ', ← conv_left]
  simp only [convolution, mul_sub, sum_sub_distrib, sub_add_eq_sub_sub]

theorem remnant_start (c : Data b r M) (P : ℤ[X]) (i : ℕ) :
    remnant c P 0 (fun _ => 0) i = C ((c.Q ^ 0).coeff i) * P := by
  simp [remnant, layer]

def leadRow (_c : Data b r M) (L t : ℕ) (V : ℕ → ℤ[X]) : ℤ[X] :=
  if r ≤ L-t then fromCoeffs (M*t) (fun i => (V i).coeff (L-t)) else 0

def quotient (c : Data b r M) (L : ℕ) (P : ℤ[X]) : ℕ → ℕ → ℤ[X]
  | 0 => fun _ => 0
  | t+1 =>
    let A := quotient c L P t
    let B := leadRow c L t (remnant c P t A)
    fun i => convolution c.Q A i + subtractor B (L-t-r) i

def residue (c : Data b r M) (L : ℕ) (P : ℤ[X]) (t : ℕ) : ℕ → ℤ[X] :=
  remnant c P t (quotient c L P t)

theorem residue_step (c : Data b r M) (L : ℕ) (P : ℤ[X]) (t i : ℕ) :
    residue c L P (t+1) i =
      convolution c.Q (residue c L P t) i -
        layer (subtractor (leadRow c L t (residue c L P t)) (L-t-r)) c.R i := by
  unfold residue
  rw [quotient, remnant_step]

theorem leadRow_deg (c : Data b r M) (L t : ℕ) (V : ℕ → ℤ[X]) :
    (leadRow c L t V).natDegree ≤ M*t := by
  unfold leadRow
  split
  · exact fromCoeffs_deg _ _
  · simp

theorem conv_supp (c : Data b r M) (V : ℕ → ℤ[X]) (t : ℕ)
    (hV : ∀ i, M*t < i → V i = 0) (i : ℕ) (hi : M*(t+1) < i) :
    convolution c.Q V i = 0 := by
  rw [Nat.mul_succ] at hi
  apply sum_eq_zero
  intro j _
  by_cases h : M < j
  · rw [coeff_eq_zero_of_natDegree_lt (c.degQ.trans_lt h), C_0, zero_mul]
  · rw [hV _ (by omega), mul_zero]

theorem quotient_supp (c : Data b r M) (L : ℕ) (P : ℤ[X]) (t i : ℕ)
    (hi : M*t < i) : quotient c L P t i = 0 := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [quotient]
    dsimp only
    rw [conv_supp c _ t ih i hi, subtractor,
      coeff_eq_zero_of_natDegree_lt ((leadRow_deg c _ _ _).trans_lt
        (by rw [Nat.mul_succ] at hi; omega)), C_0, zero_mul, add_zero]

theorem residue_supp (c : Data b r M) (L : ℕ) (P : ℤ[X]) (t i : ℕ)
    (hi : M*t < i) : residue c L P t i = 0 := by
  induction t generalizing i with
  | zero =>
    rw [residue, quotient, remnant_start, pow_zero, coeff_one, ite_eq_right (by omega), C_0, zero_mul]
  | succ t ih =>
    rw [residue_step, conv_supp c _ t ih i hi, zero_sub, neg_eq_zero]
    rw [Nat.mul_succ] at hi
    apply sum_eq_zero
    intro j _
    by_cases h : M*t < j
    · rw [subtractor, coeff_eq_zero_of_natDegree_lt ((leadRow_deg c _ _ _).trans_lt h)]
      simp
    · rw [c.supp _ (by omega), mul_zero]

#print axioms residue_supp

/-- A factor Q lowers the N-degree by one until it is strictly below r. -/
theorem residue_degree (c : Data b r M) (L : ℕ) (P : ℤ[X]) (hP : P.natDegree ≤ L)
    (t i : ℕ) : (residue c L P t i).natDegree ≤ max (r-1) (L-t) := by
  induction t generalizing i with
  | zero =>
    rw [residue, quotient, remnant_start]
    exact (natDegree_C_mul_le _ _).trans (hP.trans (le_max_right _ _))
  | succ t ih =>
    rw [residue_step]
    by_cases hd : r ≤ L-t
    · let V := residue c L P t
      let B := leadRow c L t V
      have hB (j : ℕ) : B.coeff j = (V j).coeff (L-t-r+r) := by
        rw [Nat.sub_add_cancel hd]
        unfold B leadRow
        rw [ite_eq_left hd]
        apply fromCoeffs_coeff
        intro k hk
        rw [show V k = 0 from residue_supp c L P t k hk, coeff_zero]
      have hle : (convolution c.Q V i - layer (subtractor B (L-t-r)) c.R i).natDegree ≤ L-t := by
        apply (natDegree_sub_le _ _).trans
        apply max_le
        · exact conv_bound c.Q V i _ (fun j => (ih j).trans (max_le (by omega) le_rfl))
        · exact (layer_bound c B _ _).trans (by omega)
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rcases lt_or_ge (L-t) k with h | h
      · exact coeff_eq_zero_of_natDegree_lt (hle.trans_lt h)
      · have h' : k = L-t-r+r := by omega
        rw [h']
        exact cancel_top c V B _ i hB
    · have hzero : layer (subtractor (leadRow c L t (residue c L P t)) (L-t-r)) c.R i = 0 := by
        simp [leadRow, hd, layer, subtractor]
      rw [hzero, sub_zero]
      exact conv_bound _ _ _ _ (fun j => (ih j).trans (by omega))

theorem residue_low (c : Data b r M) (L : ℕ) (P : ℤ[X]) (hP : P.natDegree ≤ L)
    (i : ℕ) : (residue c L P L i).natDegree < r := by
  have := c.hr
  exact (residue_degree c L P hP L i).trans_lt (by omega)

/-- For inputs of degree less than r, all quotient rows vanish. -/
theorem quotient_small (c : Data b r M) (L : ℕ) (P : ℤ[X]) (hP : P.natDegree < r)
    (t : ℕ) : quotient c L P t = fun _ => 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hz : leadRow c L t (remnant c P t (fun _ => 0)) = 0 := by
      unfold leadRow
      split
      · rename_i h
        ext i
        simp only [fromCoeffs, remnant, layer, zero_comp, zero_mul, sum_const_zero,
          sub_zero, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hP.trans_le h)]
        simp
      · rfl
    rw [quotient, ih]
    simp [hz, convolution, subtractor]

theorem residue_small (c : Data b r M) (L : ℕ) (P : ℤ[X]) (hP : P.natDegree < r)
    (t i : ℕ) : residue c L P t i = C ((c.Q ^ t).coeff i) * P := by
  rw [residue, quotient_small c L P hP]
  simp [remnant, layer]

theorem fall_deg (j : ℕ) : (fall ℤ j).natDegree = j := by
  unfold fall
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]

theorem fall_eval (j : ℕ) (z : ℤ) :
    (fall ℤ j).eval z = j.factorial * Ring.choose z j := by
  have he : (fall ℤ j).eval z = (descPochhammer ℤ j).eval z := by
    rw [descPochhammer_eval_eq_prod_range]
    simp only [fall, eval_prod, eval_sub, eval_X, eval_C]
  rw [he, eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]

#print axioms residue_low
#print axioms residue_small
#print axioms fall_eval
end DirectionSeven.Recurrence
