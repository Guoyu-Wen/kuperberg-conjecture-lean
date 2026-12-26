import Mathlib

/-!
For the elementary proof use the weights 1 + v_p(d), so there is no need to exclude
the primes dividing d. We choose the length L ourselves on a geometric subsequence.
The fixed-block idea is from the density project. No result from it is imported.
-/

open Finset Filter
open scoped Classical
noncomputable section
namespace DirectionSeven.Selection

def primes (P : Set ℕ) (m : ℕ) :=
  (range (m + 1)).filter (fun p => p.Prime ∧ p ∈ P)

def theta (P : Set ℕ) (m : ℕ) : ℝ := ∑ p ∈ primes P m, Real.log p

def cost (P : Set ℕ) (d m : ℕ) : ℝ :=
  ∑ p ∈ primes P m, ((d.factorization p + 1 : ℕ) : ℝ) * Real.log p

lemma mem {p m : ℕ} {P : Set ℕ} : p ∈ primes P m ↔ p ≤ m ∧ p.Prime ∧ p ∈ P := by
  simp [primes]

lemma logpos {p m : ℕ} {P : Set ℕ} (h : p ∈ primes P m) : 0 ≤ Real.log p :=
  Real.log_nonneg (by exact_mod_cast (mem.mp h).2.1.one_le)

lemma upper (P : Set ℕ) (m : ℕ) : theta P m ≤ m * Real.log 4 := by
  have h : (primorial m : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast primorial_le_four_pow m
  have h' := Real.log_le_log (by exact_mod_cast primorial_pos m : (0:ℝ) < primorial m) h
  rw [Real.log_pow, primorial, Nat.cast_prod, Real.log_prod] at h'
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) h'
    · exact fun p hp => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem.mp hp).1),
        (mem.mp hp).2.1⟩
    · intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
  · intro p hp
    exact_mod_cast (mem_filter.mp hp).2.ne_zero

lemma cost_upper (P : Set ℕ) (d m : ℕ) (hd : 0 < d) :
    cost P d m ≤ Real.log d + m * Real.log 4 := by
  have hf : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ d.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hd.ne'
  have ht : Real.log d = ∑ p ∈ d.primeFactors, (d.factorization p : ℝ) * Real.log p := by
    rw [hf, Real.log_prod]
    · simp only [Real.log_pow]
    · intro p hp
      exact pow_ne_zero _ (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero)
  unfold cost
  simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Finset.sum_add_distrib]
  refine add_le_add ?_ (upper P m)
  rw [ht]
  let f (p : ℕ) := (d.factorization p : ℝ) * Real.log p
  calc
    _ = ∑ p ∈ primes P m ∩ d.primeFactors, f p := by
      symm
      apply sum_subset inter_subset_left
      intro p hp hnot
      have h : ¬ p ∣ d := fun hpd => hnot (mem_inter.mpr
        ⟨hp, Nat.mem_primeFactors.mpr ⟨(mem.mp hp).2.1,hpd,hd.ne'⟩⟩)
      simp [f, Nat.factorization_eq_zero_of_not_dvd h]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg inter_subset_right
      intro p hp _
      exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast
        (Nat.mem_primeFactors.mp hp).1.one_le))

lemma charge {P : Set ℕ} {d A H n L : ℕ} (hn : 0 < n) (hH : 0 < H)
    (hθ : (n : ℝ) ≤ theta P (H*n) - theta P n)
    (bad : ∀ p ∈ primes P (H*n), n < p → L < (d.factorization p + 1)*p*A) :
    (L : ℝ) ≤ (H : ℝ)*A*(cost P d (H*n) - cost P d n) := by
  have sub : primes P n ⊆ primes P (H*n) := fun p hp =>
    mem.mpr ⟨(mem.mp hp).1.trans (Nat.le_mul_of_pos_left n hH), (mem.mp hp).2⟩
  have h : (L : ℝ)*(theta P (H*n) - theta P n) ≤
      (H : ℝ)*n*A*(cost P d (H*n) - cost P d n) := by
    unfold theta cost
    rw [← sum_sdiff_eq_sub sub, ← sum_sdiff_eq_sub sub, mul_sum, mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hp
    have hnp : n < p := lt_of_not_ge (fun h => hout (mem.mpr ⟨h, (mem.mp hin).2⟩))
    have hL : L ≤ H*n*A*(d.factorization p + 1) := by
      refine (bad p hin hnp).le.trans ?_
      calc
        _ ≤ (d.factorization p + 1)*(H*n)*A :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (mem.mp hin).1)
        _ = _ := by ring
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (logpos hin)
  apply (mul_le_mul_iff_left₀ (by exact_mod_cast hn : (0:ℝ) < n)).mp
  linarith [mul_le_mul_of_nonneg_left hθ (by positivity : (0:ℝ) ≤ L)]

/-- In particular the prime can be chosen after the bound B, even when d depends on L. -/
theorem choose_prime (P : Set ℕ) (β : ℝ) (hβ : 0 < β)
    (hdens : β = liminf (fun n : ℕ => theta P n / n) atTop)
    (d : ℕ → ℕ) (C : ℝ) (hd : ∀ L > 0, 0 < d L ∧ Real.log (d L) ≤ C * L)
    (A B : ℕ) (hA : 0 < A) :
    ∃ L p : ℕ, p.Prime ∧ p ∈ P ∧ B < p ∧ p ≤ L ∧ L < p^2 ∧
      ((d L).factorization p + 1)*p*A ≤ L := by
  let u := β/2
  have hu : 0 < u := half_pos hβ
  have low : ∀ᶠ n : ℕ in atTop, u * n ≤ theta P n := by
    have hb : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => theta P n / n) := by
      apply isBoundedUnder_of_eventually_ge (a := 0)
      exact Eventually.of_forall fun n =>
        div_nonneg (sum_nonneg fun _ h => logpos h) (Nat.cast_nonneg n)
    have hlt : u < liminf (fun n : ℕ => theta P n / n) atTop :=
      hdens ▸ half_lt_self hβ
    filter_upwards [eventually_lt_of_lt_liminf hlt hb, eventually_gt_atTop 0] with n h hn
    exact ((lt_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mp h).le
  obtain ⟨H,hbig⟩ := exists_nat_gt ((Real.log 4 + 1)/u)
  have hh := (div_lt_iff₀ hu).mp hbig
  have hH : 0 < H := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at hh
    linarith [Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]
  obtain ⟨k,hk⟩ := exists_nat_gt ((H : ℝ)*A*(C+Real.log 4))
  obtain ⟨N,hN⟩ := eventually_atTop.1 low
  let y := B + N + H^k + 1
  let L := H^k*y
  have hy : 0 < y := by dsimp [y]; omega
  have hL : 0 < L := by dsimp [L]; positivity
  have hs : L < y^2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by dsimp [y]; omega) hy
  by_contra none
  have acc (i : ℕ) (hi : i ≤ k) :
      (i:ℝ)*L ≤ (H:ℝ)*A*cost P (d L) (H^i*y) := by
    induction i with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact mul_nonneg (by positivity) (sum_nonneg fun _ h =>
        mul_nonneg (by positivity) (logpos h))
    | succ i ih =>
      let n := H^i*y
      have hyn : y ≤ n := Nat.le_mul_of_pos_left y (by positivity)
      have hn : n ≤ H*n := Nat.le_mul_of_pos_left _ hH
      have eq : H^(i+1)*y = H*n := by dsimp [n]; ring
      have cap : H*n ≤ L := by
        rw [← eq]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hH hi)
      have hmass : (n:ℝ) ≤ theta P (H*n) - theta P n := by
        have hh' := hN (H*n) (by dsimp [y] at hyn; omega)
        push_cast at hh'
        linarith [upper P n, mul_le_mul_of_nonneg_right hh.le (Nat.cast_nonneg n)]
      have step := charge (A := A) (d := d L) (L := L) (hy.trans_le hyn) hH hmass (by
        intro p hp hnp
        obtain ⟨hp1,hp2,hp3⟩ := mem.mp hp
        apply lt_of_not_ge
        intro yes
        exact none ⟨L,p,hp2,hp3,by dsimp [y] at hyn; omega,hp1.trans cap,
          hs.trans_le (Nat.pow_le_pow_left (hyn.trans hnp.le) 2),yes⟩)
      rw [eq, Nat.cast_add, Nat.cast_one]
      have ih' : (i:ℝ)*L ≤ (H:ℝ)*A*cost P (d L) n := ih (by omega)
      linarith
  have fin : (k:ℝ)*L ≤ (H:ℝ)*A*(C*L + L*Real.log 4) :=
    (acc k le_rfl).trans (mul_le_mul_of_nonneg_left
      ((cost_upper P (d L) L (hd L hL).1).trans
        (add_le_add_left (hd L hL).2 _)) (by positivity))
  linarith [mul_lt_mul_of_pos_right hk (by exact_mod_cast hL : (0:ℝ) < L)]

#print axioms choose_prime

end DirectionSeven.Selection
