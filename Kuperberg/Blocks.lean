import Mathlib

/-!
Integer linear factors in consecutive blocks of prime length.
The argument works at every integer input, including negative inputs.
-/

namespace DirectionSeven.Blocks

open Finset

def term (p : ℕ) (u : ℤ) (v : ℕ) (n : ℤ) (h j : ℕ) : ℤ :=
  (v : ℤ) * (n + ↑(h * p) + j) - u

def rawBlock (p : ℕ) (u : ℤ) (v : ℕ) (n : ℤ) (h : ℕ) : ℤ :=
  ∏ j ∈ range p, term p u v n h j

def block (p : ℕ) (u : ℤ) (v : ℕ) (n : ℤ) (h : ℕ) : ℤ :=
  rawBlock p u v n h / (p : ℤ)

variable {p v D m h s : ℕ} {u : ℤ}

/-- Exactly one linear factor vanishes modulo p in each block. -/
theorem unique_factor (hp : p.Prime) (hv : 0 < v) (hvp : v < p)
    (u n : ℤ) (h : ℕ) :
    ∃! j : ℕ, j ∈ range p ∧ (p : ℤ) ∣ term p u v n h j := by
  let : Fact p.Prime := ⟨hp⟩
  have hv' : (v : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hv hvp
  let a : ZMod p := (u : ZMod p) / v - ((n : ZMod p) + ↑(h * p))
  have hiff (j : ℕ) : (p : ℤ) ∣ term p u v n h j ↔ (j : ZMod p) = a := by
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p, term]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast]
    dsimp only [a]
    rw [eq_sub_iff_add_eq, eq_div_iff hv', sub_eq_zero]
    ring_nf
  refine ⟨a.val, ⟨mem_range.mpr a.val_lt, (hiff _).mpr a.natCast_zmod_val⟩, ?_⟩
  intro j hj
  have he := congrArg ZMod.val ((hiff j).mp hj.2)
  rwa [ZMod.val_natCast_of_lt (mem_range.mp hj.1)] at he

theorem rawBlock_eq (hp : p.Prime) (hv : 0 < v) (hvp : v < p)
    (u n : ℤ) (h : ℕ) :
    rawBlock p u v n h = (p : ℤ) * block p u v n h := by
  obtain ⟨j, ⟨hj, hd⟩, _⟩ := unique_factor hp hv hvp u n h
  have hd' : (p : ℤ) ∣ rawBlock p u v n h :=
    hd.trans (dvd_prod_of_mem (term p u v n h) hj)
  exact (Int.mul_ediv_cancel' hd').symm

private theorem not_dvd_prod {ι : Type*} {S : Finset ι} {f : ι → ℤ}
    (hp : p.Prime) (hf : ∀ i ∈ S, ¬ (p : ℤ) ∣ f i) :
    ¬ (p : ℤ) ∣ ∏ i ∈ S, f i := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← CharP.intCast_eq_zero_iff (ZMod p) p, Int.cast_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  rw [Ne, CharP.intCast_eq_zero_iff (ZMod p) p]
  exact hf i hi

/-- At the candidate last index every linear factor lies strictly between 0 and p². -/
theorem factor_bounds (hv : 0 < v) (hvD : v ≤ D) (hu : |u| ≤ (D : ℤ))
    (hDm : D < m) (hmp : m < p) (hcap : (h+1)*p ≤ s)
    (hsq : D*(p+s)+D < p^2) {j : ℕ} (hj : j < p) :
    0 < term p u v m h j ∧ term p u v m h j < (p : ℤ)^2 := by
  rw [Nat.add_mul, one_mul] at hcap
  have h1 : D < v * (m + h*p + j) := by
    exact lt_of_lt_of_le (by omega : D < m + h*p + j) (Nat.le_mul_of_pos_left _ hv)
  have h2 : v * (m + h*p + j) + D < p^2 :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul hvD (by omega : m+h*p+j ≤ p+s)) D) hsq
  have h1' : (D : ℤ) < (v : ℤ) * (m + ↑(h*p) + j : ℤ) := by exact_mod_cast h1
  have h2' : (v : ℤ) * (m + ↑(h*p) + j : ℤ) + D < (p : ℤ)^2 := by exact_mod_cast h2
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  unfold term
  omega

/-- Dividing out the single factor p leaves a nonzero residue. -/
theorem block_unit (hp : p.Prime) (hv : 0 < v) (hvD : v ≤ D) (hu : |u| ≤ (D : ℤ))
    (hDm : D < m) (hmp : m < p) (hcap : (h+1)*p ≤ s)
    (hsq : D*(p+s)+D < p^2) :
    ¬ (p : ℤ) ∣ block p u v m h := by
  have hvp := hvD.trans_lt (hDm.trans hmp)
  obtain ⟨j, ⟨hj, hd⟩, huniq⟩ := unique_factor hp hv hvp u m h
  obtain ⟨w, hw⟩ := hd
  have hrest : ¬ (p : ℤ) ∣ ∏ k ∈ (range p).erase j, term p u v m h k := by
    apply not_dvd_prod hp
    intro k hk hk'
    obtain ⟨hne, hmem⟩ := mem_erase.mp hk
    exact hne (huniq k ⟨hmem, hk'⟩)
  have hw' : ¬ (p : ℤ) ∣ w := by
    intro hdiv
    have hd2 : (p : ℤ)^2 ∣ term p u v m h j := by
      rw [hw, sq]
      exact mul_dvd_mul (dvd_refl _) hdiv
    obtain ⟨ht0, ht2⟩ := factor_bounds hv hvD hu hDm hmp hcap hsq (mem_range.mp hj)
    exact ht2.not_ge (Int.le_of_dvd ht0 hd2)
  have heq : block p u v m h = w * ∏ k ∈ (range p).erase j, term p u v m h k := by
    apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
    rw [← rawBlock_eq hp hv hvp, rawBlock, ← mul_prod_erase _ _ hj, hw, mul_assoc]
  rw [heq]
  exact fun hd => ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd).elim hw' hrest

variable {r k : ℕ}

/-- Integer linear factors are indexed with multiplicities. -/
def linearProduct (U : Fin r → ℤ) (V : Fin r → ℕ) (z : ℤ) : ℤ :=
  ∏ i, ((V i : ℤ) * z - U i)

/-- Product of k normalized blocks for each of the r linear factors. -/
def whole (p : ℕ) (U : Fin r → ℤ) (V : Fin r → ℕ) (k : ℕ) (n : ℤ) : ℤ :=
  ∏ h ∈ range k, ∏ i, block p (U i) (V i) n h

variable {U : Fin r → ℤ} {V : Fin r → ℕ}

/-- The normalization divides the unbroken product exactly at every integer n. -/
theorem whole_eq (hp : p.Prime) (hV : ∀ i, 0 < V i) (hVp : ∀ i, V i < p)
    (U : Fin r → ℤ) (k : ℕ) (n : ℤ) :
    (∏ t ∈ range (k*p), linearProduct U V (n + t)) =
      (p : ℤ)^(r*k) * whole p U V k n := by
  unfold whole
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (∏ j ∈ range p, linearProduct U V (n + ↑(k*p+j))) =
        (p : ℤ)^r * ∏ i, block p (U i) (V i) n k := by
      unfold linearProduct
      rw [Finset.prod_comm]
      calc
        _ = ∏ i, rawBlock p (U i) (V i) n k := by
          simp only [rawBlock, term, Nat.cast_add, add_assoc]
        _ = ∏ i, ((p : ℤ) * block p (U i) (V i) n k) :=
          prod_congr rfl fun i _ => rawBlock_eq hp (hV i) (hVp i) _ _ _
        _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [Nat.succ_mul, prod_range_add, ih, hstep, prod_range_succ, Nat.mul_succ, pow_add]
    ring

/-- The normalized value at m is a unit modulo p. -/
theorem whole_unit (hp : p.Prime) (hV : ∀ i, 0 < V i) (hVD : ∀ i, V i ≤ D)
    (hU : ∀ i, |U i| ≤ (D : ℤ)) (hDm : D < m) (hmp : m < p)
    (hsq : D*(p+k*p)+D < p^2) :
    ¬ (p : ℤ) ∣ whole p U V k m := by
  unfold whole
  apply not_dvd_prod hp
  intro h hh
  apply not_dvd_prod hp
  intro i _
  exact block_unit hp (hV i) (hVD i) (hU i) hDm hmp
    (Nat.mul_le_mul_right p (mem_range.mp hh)) hsq

/-- The raw product at m is divisible by p^(rk), but not by p^(rk+1). -/
theorem exact_power (hp : p.Prime) (hV : ∀ i, 0 < V i) (hVD : ∀ i, V i ≤ D)
    (hU : ∀ i, |U i| ≤ (D : ℤ)) (hDm : D < m) (hmp : m < p)
    (hsq : D*(p+k*p)+D < p^2) :
    let q := ∏ t ∈ range (k*p), linearProduct U V ((m : ℤ) + t)
    (p : ℤ)^(r*k) ∣ q ∧ ¬ (p : ℤ)^(r*k+1) ∣ q := by
  dsimp only
  rw [whole_eq hp hV (fun i => (hVD i).trans_lt (hDm.trans hmp)), pow_succ]
  refine ⟨dvd_mul_right _ _, ?_⟩
  rw [mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0))]
  exact whole_unit hp hV hVD hU hDm hmp hsq

/-- Termwise multiplication preserves the last nonzero index modulo p on ℤ. -/
theorem preserve_last (hp : p.Prime) (hV : ∀ i, 0 < V i) (hVD : ∀ i, V i ≤ D)
    (hU : ∀ i, |U i| ≤ (D : ℤ)) (hDm : D < m) (hmp : m < p)
    (hsq : D*(p+k*p)+D < p^2) (b : ℤ → ℤ)
    (hm : ¬ (p : ℤ) ∣ b m) (ht : ∀ n : ℤ, (m : ℤ) < n → (p : ℤ) ∣ b n) :
    let x := fun n : ℤ => whole p U V k n * b n
    (¬ (p : ℤ) ∣ x m) ∧ ∀ n : ℤ, (m : ℤ) < n → (p : ℤ) ∣ x n := by
  have hunit := whole_unit hp hV hVD hU hDm hmp hsq
  refine ⟨fun hd => ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd).elim hunit hm, ?_⟩
  exact fun n hn => dvd_mul_of_dvd_right (ht n hn) _

open Polynomial

/-- A single factor of the multiplier is a rational polynomial of degree at most p. -/
noncomputable def blockPoly (p : ℕ) (u : ℤ) (v h : ℕ) : ℚ[X] :=
  C (p : ℚ)⁻¹ * ∏ j ∈ range p,
    (C (v : ℚ) * (X + C (↑(h*p) : ℚ) + C (j : ℚ)) - C (u : ℚ))

theorem blockPoly_degree (p : ℕ) (u : ℤ) (v h : ℕ) :
    (blockPoly p u v h).natDegree ≤ p := by
  unfold blockPoly
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc
    _ ≤ ∑ _j ∈ range p, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro j _
      refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ?_ (by simp)))
      exact (natDegree_add_le _ _).trans (by rw [natDegree_X, natDegree_C]; decide)
    _ = p := by simp

theorem blockPoly_eval (hp : p.Prime) (hv : 0 < v) (hvp : v < p)
    (u n : ℤ) (h : ℕ) :
    (blockPoly p u v h).eval (n : ℚ) = (block p u v n h : ℚ) := by
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  calc
    _ = (p : ℚ)⁻¹ * (rawBlock p u v n h : ℚ) := by
      simp only [blockPoly, rawBlock, term, eval_prod, eval_sub, eval_mul, eval_add, eval_X,
        eval_C, Int.cast_prod, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast]
    _ = _ := by
      rw [rawBlock_eq hp hv hvp, Int.cast_mul, Int.cast_natCast, inv_mul_cancel_left₀ hpQ]

/-- Stability under low-degree integer-valued polynomials implies stability under
the full multiplier. No degree bound on the full product is needed. -/
theorem whole_closed (hp : p.Prime) (hV : ∀ i, 0 < V i) (hVp : ∀ i, V i < p)
    (U : Fin r → ℤ) (k : ℕ) (S : Set (ℤ → ℚ))
    (hS : ∀ f : ℚ[X], f.natDegree ≤ p → (∀ n : ℤ, ∃ z : ℤ, f.eval (n : ℚ) = (z : ℚ)) →
      ∀ x ∈ S, (fun n : ℤ => f.eval (n : ℚ) * x n) ∈ S)
    {b : ℤ → ℚ} (hb : b ∈ S) :
    (fun n : ℤ => (whole p U V k n : ℚ) * b n) ∈ S := by
  have hblock (h : ℕ) (i : Fin r) (x : ℤ → ℚ) (hx : x ∈ S) :
      (fun n : ℤ => (block p (U i) (V i) n h : ℚ) * x n) ∈ S := by
    have he := hS (blockPoly p (U i) (V i) h) (blockPoly_degree ..)
      (fun n => ⟨_, blockPoly_eval hp (hV i) (hVp i) _ n _⟩) x hx
    simpa only [blockPoly_eval hp (hV i) (hVp i)] using he
  have hrow (h : ℕ) (I : Finset (Fin r)) (x : ℤ → ℚ) (hx : x ∈ S) :
      (fun n : ℤ => (∏ i ∈ I, (block p (U i) (V i) n h : ℚ)) * x n) ∈ S := by
    induction I using Finset.induction_on with
    | empty => simpa using hx
    | @insert i I hi ih =>
      simp only [prod_insert hi, mul_assoc]
      exact hblock h i _ ih
  induction k with
  | zero => simpa [whole] using hb
  | succ k ih =>
    have he := hrow k univ _ ih
    simpa only [whole, prod_range_succ, Int.cast_mul, Int.cast_prod, mul_assoc, mul_left_comm,
      mul_comm] using he

#print axioms unique_factor
#print axioms rawBlock_eq
#print axioms factor_bounds
#print axioms block_unit
#print axioms whole_eq
#print axioms whole_unit
#print axioms exact_power
#print axioms preserve_last
#print axioms blockPoly_degree
#print axioms blockPoly_eval
#print axioms whole_closed

end DirectionSeven.Blocks
