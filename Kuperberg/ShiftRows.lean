import Kuperberg.Shift
import Kuperberg.Frame
import Kuperberg.Minors

/-!
Cramer's rule on independent coordinates, followed by cancellation of
the common operator on bilateral sequences bounded below.
-/
namespace DirectionSeven.Shift
open Polynomial Finset Tail
open scoped Matrix
noncomputable section

variable {r K : ℕ} {b : ℕ → ℤ} {j : Fin r → ℕ}
  {P Q G : ℤ[X]} {x y : ℤ → ℤ}

theorem act_one (x : ℤ → ℤ) (n : ℤ) : act 1 x n = x n := by
  have h : (1 : ℤ[X]).support = {0} := by simpa using support_C (one_ne_zero : (1 : ℤ) ≠ 0)
  rw [act, h, Finset.sum_singleton]
  change (1 : ℤ[X]).coeff 0 * _ = _
  simp

theorem act_mul (P Q : ℤ[X]) (x : ℤ → ℤ) (n : ℤ) :
    act (P*Q) x n = act P (act Q x) n := by
  induction P using Polynomial.induction_on' with
  | add P R hp hr => rw [add_mul, act_add, hp, hr, act_add]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, act_C_mul, Join.shift_act, act_C_mul,
      ← mul_one (X^i : ℤ[X]), Join.shift_act, act_one]

theorem act_comm (P Q : ℤ[X]) (x : ℤ → ℤ) (n : ℤ) :
    act P (act Q x) n = act Q (act P x) n := by
  rw [← act_mul, ← act_mul, mul_comm]

theorem act_sum {ι : Type*} (I : Finset ι) (P : ι → ℤ[X]) (x : ℤ → ℤ) (n : ℤ) :
    act (∑ i ∈ I, P i) x n = ∑ i ∈ I, act (P i) x n := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [act]
  | @insert i I hi ih => rw [sum_insert hi, sum_insert hi, act_add, ih]

theorem act_sum_seq {ι : Type*} (P : ℤ[X]) (I : Finset ι) (x : ι → ℤ → ℤ) (n : ℤ) :
    act P (fun z => ∑ i ∈ I, x i z) n = ∑ i ∈ I, act P (x i) n := by
  simp only [act, mul_sum]
  exact sum_comm

def Lower (x : ℤ → ℤ) : Prop := ∃ m : ℤ, ∀ n : ℤ, n < m → x n = 0

theorem Lower.col (b : ℕ → ℤ) (u : ℕ) : Lower (col b u) :=
  ⟨0,fun _ hn => by simp [Shift.col, weighted, not_le.mpr hn]⟩

theorem Lower.act (hx : Lower x) (P : ℤ[X]) : Lower (Tail.act P x) := by
  obtain ⟨m,hm⟩ := hx
  refine ⟨m-P.natDegree,fun n hn => sum_eq_zero fun i hi => ?_⟩
  have h := le_natDegree_of_mem_supp i hi
  rw [hm _ (by omega), mul_zero]

theorem Lower.sum {ι : Type*} {I : Finset ι} {x : ι → ℤ → ℤ} (h : ∀ i, Lower (x i)) :
    Lower (fun n => ∑ i ∈ I, x i n) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨a,ha⟩ := h i
    obtain ⟨b,hb⟩ := ih
    refine ⟨min a b,fun n hn => ?_⟩
    dsimp only at hb ⊢
    rw [sum_insert hi, ha n (by omega), hb n (by omega), add_zero]

/-- Compare the earliest nonzero position using the top coefficient.
Bilateral indexing is used even when n - natDegree is negative. -/
theorem act_inj (hP : P ≠ 0) (hx : Lower x) (hy : Lower y)
    (h : ∀ n : ℤ, act P x n = act P y n) :
    ∀ n : ℤ, x n = y n := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  let d := P.natDegree
  have hd : d ∈ P.support := mem_support_iff.mpr (by
    rw [show d = P.natDegree from rfl, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hP)
  have hh (n : ℤ) (ih : ∀ z, z < n → x z = y z) : x n = y n := by
    have he := h (n-d)
    rw [act, act, ← add_sum_erase _ _ hd, ← add_sum_erase _ _ hd, sub_add_cancel] at he
    have er : (∑ i ∈ P.support.erase d, P.coeff i * x (n-d+i)) =
        ∑ i ∈ P.support.erase d, P.coeff i * y (n-d+i) := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      have hle : i ≤ d := le_natDegree_of_mem_supp i hi
      rw [ih _ (by omega)]
    rw [er] at he
    exact mul_left_cancel₀ (mem_support_iff.mp hd) (add_right_cancel he)
  have e (k : ℕ) : ∀ n : ℤ, n < min a b + k → x n = y n := by
    induction k with
    | zero => exact fun n hn => by rw [ha n (by omega), hb n (by omega)]
    | succ k ih => exact fun n hn => hh n fun z hz => ih z (by omega)
  exact fun n => e (n - min a b + 1).toNat n (by omega)

#print axioms act_mul
#print axioms act_inj

def Y (b : ℕ → ℤ) (k : ℕ) := weighted b (fun z => z^k)

theorem act_range {N : ℕ} (hP : P.natDegree < N) (x : ℤ → ℤ) (n : ℤ) :
    act P x n = ∑ u : Fin N, P.coeff u.val * x (n+u.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun u => P.coeff u * x (n+u))]
  apply sum_subset
  · exact fun u hu => mem_range.mpr ((le_natDegree_of_mem_supp u hu).trans_lt hP)
  intro u _ hu
  rw [notMem_support_iff.mp hu, zero_mul]

theorem independent_Y (h : ∀ N, Frame.Free b r N)
    (T : Fin r → ℤ[X]) (he : ∀ n : ℤ, ∑ i, act (T i) (Y b i.val) n = 0) :
    ∀ i, T i = 0 := by
  let N := (∑ i, (T i).natDegree) + 1
  have hN (i : Fin r) : (T i).natDegree < N := Nat.lt_succ_of_le
    (single_le_sum (f := fun i => (T i).natDegree) (fun _ _ => Nat.zero_le _) (mem_univ i))
  let c := fun i : Fin r × Fin N => ((T i.1).coeff i.2.val : ℚ)
  have hc : ∑ i, c i • (fun n : ℤ => (Frame.entry b i n : ℚ)) = 0 := by
    ext n
    simp only [Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, Frame.entry, c]
    have he' := congrArg (fun z : ℤ => (z : ℚ)) (he n)
    simp only [act_range (hN _), Y, Int.cast_zero, Int.cast_sum, Int.cast_mul] at he'
    exact he'
  intro i
  ext t
  rw [coeff_zero]
  by_cases ht : t < N
  · have he' := Fintype.linearIndependent_iff.mp (h N) c hc (i, ⟨t,ht⟩)
    exact_mod_cast (show ((T i).coeff t : ℚ) = 0 from he')
  · exact coeff_eq_zero_of_natDegree_lt ((hN i).trans_le (le_of_not_gt ht))

#print axioms independent_Y

variable {p : ℕ} {U : ℕ → Fin r → ℤ[X]}

def Coordinates (b : ℕ → ℤ) (U : ℕ → Fin r → ℤ[X]) (P : ℤ[X]) (L : ℕ) : Prop :=
  ∀ u ≤ L, ∀ n : ℤ, act P (col b u) n = ∑ i, act (U u i) (Y b i.val) n

theorem apply_one {L u : ℕ} (hcol : Coordinates b U P L) (hu : u ≤ L)
    (A : ℤ[X]) (n : ℤ) :
    act P (act A (col b u)) n = ∑ i, act (A * U u i) (Y b i.val) n := by
  rw [act_comm, funext (hcol u hu),
    act_sum_seq A univ (fun i => act (U u i) (Y b i.val))]
  simp only [act_mul]

theorem apply_coords {L : ℕ} (hcol : Coordinates b U P L)
    (hj : ∀ i, j i ≤ L) (A : Fin r → ℤ[X]) (n : ℤ) :
    act P (fun z => ∑ i, act (A i) (col b (j i)) z) n =
      ∑ k, act (∑ i, A i * U (j i) k) (Y b k.val) n := by
  rw [act_sum_seq P univ (fun i => act (A i) (col b (j i)))]
  simp only [apply_one hcol (hj _), act_sum]
  exact sum_comm

theorem normalized_cramer (hp : p.Prime) (h : Minors.Chosen p K U)
    {u : ℕ} (hu : u ≤ K+p) (k : Fin r) :
    h.G * U u k = ∑ i, h.T u i * U (h.J i) k := by
  let A := Matrix.of fun i => U (h.J i)
  have hdet : A.det = C ((p : ℤ)^h.a) * h.G := h.eqn_G
  have hc (i : Fin r) : Aᵀ.cramer (U u) i = C ((p : ℤ)^h.a) * h.T u i := by
    rw [Matrix.cramer_transpose_apply, ← h.eqn_T hu i, Minors.det]
    congr 1
    ext x y : 2
    by_cases e : x = i
    · simp [e]
    · simp [e, A]
  have he := congrFun (Matrix.mulVec_cramer Aᵀ (U u)) k
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hc, Matrix.det_transpose,
    hdet, Pi.smul_apply, smul_eq_mul] at he
  apply mul_left_cancel₀ (show C ((p : ℤ)^h.a) ≠ 0 by
    exact C_ne_zero.mpr (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)))
  rw [← mul_assoc, ← he, mul_sum]
  exact sum_congr rfl fun i _ => by change U (h.J i) k * _ = _; ring

theorem row_identity (hp : p.Prime) (h : Minors.Chosen p K U)
    (hP : P ≠ 0) (hcol : Coordinates b U P (K+p)) {u : ℕ} (hu : u ≤ K+p) :
    ∀ n : ℤ, act h.G (col b u) n = ∑ i, act (h.T u i) (col b (h.J i)) n := by
  have hj (i : Fin r) : h.J i ≤ K+p := (h.bound i).trans (Nat.le_add_right _ _)
  refine act_inj hP ((Lower.col _ _).act _)
    (Lower.sum (x := fun i => act (h.T u i) (col b (h.J i)))
      (fun _ => (Lower.col _ _).act _)) (fun n => ?_)
  rw [apply_one hcol hu, apply_coords hcol hj]
  simp only [normalized_cramer hp h hu]

theorem rows_of_chosen (hp : p.Prime) (h : Minors.Chosen p K U)
    (hP : P ≠ 0) (hcol : Coordinates b U P (K+p)) : Rows b h.J h.G K :=
  fun u hu => ⟨h.T u,row_identity hp h hP hcol (hu.trans (Nat.le_add_right _ _))⟩

theorem independent_of_chosen (hp : p.Prime) (h : Minors.Chosen p K U)
    (hfree : ∀ N, Frame.Free b r N) (hcol : Coordinates b U P (K+p)) :
    Independent b h.J := by
  intro T hT
  let A := Matrix.of fun i => U (h.J i)
  have hd : Aᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    change Minors.det U h.J ≠ 0
    rw [h.eqn_G]
    apply mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)))
    intro he
    exact h.nonzero (by change h.G.map _ = 0; rw [he, Polynomial.map_zero])
  have hj (i : Fin r) : h.J i ≤ K+p := (h.bound i).trans (Nat.le_add_right _ _)
  have hz : ∀ k, (∑ i, T i * U (h.J i) k) = 0 := by
    apply independent_Y hfree (fun k => ∑ i, T i * U (h.J i) k)
    intro n
    rw [← apply_coords hcol hj T, funext hT]
    simp [act]
  have hzero : T = 0 := by
    apply Matrix.mulVec_injective_of_det_ne_zero hd
    rw [Matrix.mulVec_zero]
    ext k : 1
    simpa only [Matrix.mulVec, dotProduct, A, Matrix.transpose_apply, Matrix.of_apply,
      mul_comm, Pi.zero_apply] using hz k
  exact fun i => congrFun hzero i

#print axioms normalized_cramer
#print axioms row_identity
#print axioms rows_of_chosen
#print axioms independent_of_chosen
end
end DirectionSeven.Shift
