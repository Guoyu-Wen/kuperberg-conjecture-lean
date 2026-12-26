import Mathlib

/-!
Ordered grid collisions for a binary homogeneous form. The scaling idea also
appears in ruzsa-elementary-phase2/lean/Collision.lean. Here we use a coefficient
sum and count every root modulo p, including collisions in both coordinates.
There is no lifting modulo p² and no import of that file.
-/
namespace DirectionSeven.Grid

open Finset

/-- The coefficient list is read from degree zero through degree d. -/
def form {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → ℤ) (a b : R) : R :=
  ∑ i ∈ range (d + 1), (c i : R) * a ^ i * b ^ (d - i)

theorem scale {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → ℤ) (b z : R) :
    form d c (b * z) b = b ^ d * form d c z 1 := by
  rw [form, form, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hid : b ^ i * b ^ (d - i) = b ^ d := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [mul_pow, one_pow, ← hid]
  ring

theorem cast_form {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → ℤ) (a b : ℤ) :
    ((form d c a b : ℤ) : R) = form d c (a : R) (b : R) := by
  simp [form]

theorem nonzero_form {d : ℕ} {c : ℕ → ℤ} (hc : c d ≠ 0)
    (hr : ∀ z : ℚ, form d c z 1 ≠ 0) {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) :
    form d c a b ≠ 0 := by
  by_cases hb : b = 0
  · have ha := hab.resolve_right (not_not.mpr hb)
    rw [hb, form, sum_eq_single_of_mem d (mem_range.mpr (Nat.lt_succ_self d))]
    · simp [hc, ha]
    · intro i hi hid
      have hi' := mem_range.mp hi
      rw [zero_pow (by omega : d - i ≠ 0), mul_zero]
  · have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    intro hz
    have hq := mul_ne_zero (pow_ne_zero d hb') (hr ((a : ℚ) / b))
    rw [← scale, mul_div_cancel₀ _ hb', ← cast_form, hz, Int.cast_zero] at hq
    exact hq rfl

theorem form_bound {a b : ℤ} {h : ℕ} (ha : a.natAbs ≤ h) (hb : b.natAbs ≤ h)
    (d : ℕ) (c : ℕ → ℤ) :
    (form d c a b).natAbs ≤ (∑ i ∈ range (d + 1), (c i).natAbs) * h ^ d := by
  rw [form, sum_mul]
  refine (Int.natAbs_sum_le _ _).trans (sum_le_sum ?_)
  intro i hi
  have he : h ^ i * h ^ (d - i) = h ^ d := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.cast_id,
    mul_assoc, ← he]
  gcongr

def hits {p d : ℕ} (z : Fin d → ZMod p) (a b : ℤ) : Finset (Fin d) :=
  univ.filter fun i => (a : ZMod p) = (b : ZMod p) * z i

/-- If two different roots coincide on the same pair of points, both
coordinates of the difference vanish modulo p, giving all d powers at once. -/
theorem hits_dvd {p d : ℕ} {c : ℕ → ℤ} (hp : p.Prime) (z : Fin d → ZMod p)
    (hz : Function.Injective z) (hr : ∀ i, form d c (z i) 1 = 0) (a b : ℤ) :
    p ^ (hits z a b).card ∣ (form d c a b).natAbs := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← Int.natCast_dvd, Nat.cast_pow]
  rcases (hits z a b).eq_empty_or_nonempty with h | ⟨i, hi⟩
  · simp [h]
  have he := (mem_filter.mp hi).2
  by_cases hb : (b : ZMod p) = 0
  · have ha : (a : ZMod p) = 0 := by rw [he, hb, zero_mul]
    have had := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
    have hbd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
    have hc : (hits z a b).card ≤ d := by
      simpa using card_le_univ (hits z a b)
    apply dvd_trans (pow_dvd_pow (p : ℤ) hc)
    rw [form]
    apply dvd_sum
    intro k hk
    have heq : (p : ℤ) ^ k * p ^ (d - k) = (p : ℤ) ^ d := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
    rw [mul_assoc, ← heq]
    exact dvd_mul_of_dvd_right
      (mul_dvd_mul (pow_dvd_pow_of_dvd had _) (pow_dvd_pow_of_dvd hbd _)) _
  · have hle : (hits z a b).card ≤ 1 := by
      apply card_le_one.mpr
      intro j hj k hk
      exact hz (mul_left_cancel₀ hb (((mem_filter.mp hj).2).symm.trans (mem_filter.mp hk).2))
    apply dvd_trans (pow_dvd_pow (p : ℤ) hle)
    rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd, cast_form, he, scale, hr, mul_zero]

variable {ι : Type*} [Fintype ι]

/-- Count ordered pairs of different points with the same image. -/
theorem collision_count {p : ℕ} [NeZero p] (f : ι → ZMod p) :
    (Fintype.card ι) ^ 2 ≤ p * (Fintype.card ι +
      ∑ q ∈ (univ : Finset ι).offDiag, if f q.1 = f q.2 then 1 else 0) := by
  classical
  let w (z : ZMod p) : ℕ := ∑ i : ι, if f i = z then 1 else 0
  let eqn (q : ι × ι) : ℕ := if f q.1 = f q.2 then 1 else 0
  have hw : (∑ z, w z) = Fintype.card ι := by
    unfold w
    rw [sum_comm]
    simp
  have hd : (∑ q ∈ (univ : Finset ι).diag, eqn q) = Fintype.card ι := by
    calc
      _ = ∑ _q ∈ (univ : Finset ι).diag, (1 : ℕ) := by
        apply sum_congr rfl
        intro q hq
        simp [eqn, (mem_diag.mp hq).2]
      _ = _ := by simp
  have hs : (∑ z, w z ^ 2) = ∑ q ∈ (univ : Finset ι) ×ˢ univ, eqn q := by
    simp only [w, sq, sum_mul_sum]
    rw [sum_comm, sum_product]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp [eqn, eq_comm]
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := w)
  rw [hw, card_univ, ZMod.card, hs, ← diag_union_offDiag,
    sum_union (disjoint_diag_offDiag _), hd] at h
  exact h

def product (d : ℕ) (c : ℕ → ℤ) (x y : ι → ℤ) : ℕ :=
  ∏ q ∈ (univ : Finset ι).offDiag,
    (form d c (x q.1 - x q.2) (y q.1 - y q.2)).natAbs

def Split (d : ℕ) (c : ℕ → ℤ) (p : ℕ) : Prop :=
  ∃ z : Fin d → ZMod p, Function.Injective z ∧ ∀ i, form d c (z i) 1 = 0

theorem per_prime {p d : ℕ} {c : ℕ → ℤ} (hp : p.Prime) (hs : Split d c p)
    (x y : ι → ℤ) :
    ∃ k : ℕ, p ^ k ∣ product d c x y ∧
      d * (Fintype.card ι) ^ 2 ≤ p * (d * Fintype.card ι + k) := by
  obtain ⟨z, hz, hr⟩ := hs
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let pairs := (univ : Finset ι).offDiag
  let count (q : ι × ι) := (hits z (x q.1 - x q.2) (y q.1 - y q.2)).card
  refine ⟨∑ q ∈ pairs, count q, ?_, ?_⟩
  · rw [← prod_pow_eq_pow_sum, product]
    exact prod_dvd_prod_of_dvd _ _ fun q _ => hits_dvd hp z hz hr _ _
  · let f (i : Fin d) (u : ι) := (x u : ZMod p) - (y u : ZMod p) * z i
    have hcount (q : ι × ι) : count q =
        ∑ i : Fin d, if f i q.1 = f i q.2 then 1 else 0 := by
      simp only [count, hits, card_filter, Int.cast_sub, sub_mul]
      apply sum_congr rfl
      intro i _
      congr 1
      unfold f
      exact propext sub_eq_sub_iff_sub_eq_sub
    have hsum := sum_le_sum (s := (univ : Finset (Fin d)))
      (fun i _ => collision_count (f i))
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      ← mul_sum, sum_add_distrib] at hsum
    simp_rw [hcount]
    rw [sum_comm]
    exact hsum

/-- Combine all prime powers by coprimality before taking logarithms. -/
theorem log_lower {S : Finset ℕ} {d n Z : ℕ} (hZ : 0 < Z)
    (hp : ∀ p ∈ S, Nat.Prime p)
    (h : ∀ p ∈ S, ∃ k : ℕ, p ^ k ∣ Z ∧ d * n ^ 2 ≤ p * (d * n + k)) :
    (d : ℝ) * n ^ 2 * (∑ p ∈ S, Real.log p / p) ≤
      (d : ℝ) * n * (∑ p ∈ S, Real.log p) + Real.log Z := by
  classical
  have aux (p : ℕ) : ∃ k : ℕ, p ^ k ∣ Z ∧ (p ∈ S → d * n ^ 2 ≤ p * (d * n + k)) := by
    by_cases hs : p ∈ S
    · obtain ⟨k, hk, hk'⟩ := h p hs
      exact ⟨k, hk, fun _ => hk'⟩
    · exact ⟨0, by simp, fun h' => (hs h').elim⟩
  choose k hk using aux
  have dvd : (∏ p ∈ S, p ^ k p) ∣ Z := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_prod]
    refine prod_dvd_of_coprime (fun a ha b hb hab => ?_) (fun p _ => ?_)
    · exact (Nat.coprime_pow_primes _ _ (hp a ha) (hp b hb) hab).isCoprime
    · exact Int.natCast_dvd_natCast.mpr (hk p).1
  have hpow (p : ℕ) (hs : p ∈ S) : 0 < ((p ^ k p : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (hp p hs).pos (k p)
  have hl : (∑ p ∈ S, (k p : ℝ) * Real.log p) ≤ Real.log Z := by
    have hle : (∏ p ∈ S, ((p ^ k p : ℕ) : ℝ)) ≤ (Z : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hZ dvd
    have hlog := Real.log_le_log (prod_pos hpow) hle
    rw [Real.log_prod (fun p h' => (hpow p h').ne')] at hlog
    simpa only [Nat.cast_pow, Real.log_pow] using hlog
  calc
    _ = ∑ p ∈ S, (d : ℝ) * n ^ 2 * (Real.log p / p) := mul_sum _ _ _
    _ ≤ ∑ p ∈ S, ((d : ℝ) * n + k p) * Real.log p := by
      apply sum_le_sum
      intro p hs
      have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (hp p hs).one_lt.le
      have hx : (d : ℝ) * n ^ 2 ≤ p * ((d : ℝ) * n + k p) := by
        exact_mod_cast (hk p).2 hs
      rw [← mul_div_assoc, div_le_iff₀ (zero_lt_one.trans_le h1)]
      convert mul_le_mul_of_nonneg_right hx (Real.log_nonneg h1) using 1
      ring
    _ = (d : ℝ) * n * (∑ p ∈ S, Real.log p) + ∑ p ∈ S, (k p : ℝ) * Real.log p := by
      simp only [add_mul, sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add_right hl _

def weight (d : ℕ) (c : ℕ → ℤ) : ℕ := ∑ i ∈ range (d + 1), (c i).natAbs

theorem weight_pos {d : ℕ} {c : ℕ → ℤ} (hc : c d ≠ 0) : 0 < weight d c := by
  exact lt_of_lt_of_le (Int.natAbs_pos.mpr hc)
    (single_le_sum (f := fun i => (c i).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_self d)))

def xcoord {h : ℕ} (q : Fin h × Fin h) : ℤ := q.1.val
def ycoord {h : ℕ} (q : Fin h × Fin h) : ℤ := q.2.val

/-- Ordered differences of the h by h grid, with the diagonal omitted. -/
theorem grid_product {h d : ℕ} {c : ℕ → ℤ} (hh : 0 < h) (hc : c d ≠ 0)
    (hr : ∀ z : ℚ, form d c z 1 ≠ 0) :
    let Z := product d c (xcoord (h := h)) ycoord
    0 < Z ∧ Z ≤ (weight d c * h ^ d) ^ ((h ^ 2) ^ 2) := by
  let S := (univ : Finset (Fin h × Fin h)).offDiag
  constructor
  · apply prod_pos
    intro q hq
    apply Int.natAbs_pos.mpr
    apply nonzero_form hc hr
    by_contra! he
    apply (mem_offDiag.mp hq).2.2
    exact Prod.ext (Fin.ext (Int.ofNat_inj.mp (sub_eq_zero.mp he.1)))
      (Fin.ext (Int.ofNat_inj.mp (sub_eq_zero.mp he.2)))
  · have hpos : 1 ≤ weight d c * h ^ d := Nat.mul_pos (weight_pos hc) (pow_pos hh _)
    have hcard : S.card ≤ (h ^ 2) ^ 2 := by
      simp [S, sq, offDiag_card]
    calc
      _ ≤ ∏ _q ∈ S, weight d c * h ^ d := by
        rw [product]
        apply prod_le_prod
        intro q _
        apply form_bound
        · unfold xcoord
          omega
        · unfold ycoord
          omega
      _ = (weight d c * h ^ d) ^ S.card := prod_const _
      _ ≤ _ := Nat.pow_le_pow_right hpos hcard

/-- Explicit finite comparison, with B bounding the total log mass divided by h². -/
theorem grid_bound {h d : ℕ} {c : ℕ → ℤ} (hh : 0 < h) (hc : c d ≠ 0)
    (hr : ∀ z : ℚ, form d c z 1 ≠ 0) {S : Finset ℕ} {B : ℝ}
    (hp : ∀ p ∈ S, Nat.Prime p) (hs : ∀ p ∈ S, Split d c p)
    (hm : ∑ p ∈ S, Real.log p ≤ B * (h : ℝ) ^ 2) :
    (d : ℝ) * (∑ p ∈ S, Real.log p / p) ≤
      Real.log (weight d c) + d * Real.log h + d * B := by
  let Z := product d c (xcoord (h := h)) ycoord
  obtain ⟨hZ, hZu⟩ := grid_product hh hc hr
  have hlow := log_lower hZ hp (fun p h' => per_prime (hp p h') (hs p h') _ _)
  have hn : Fintype.card (Fin h × Fin h) = h ^ 2 := by simp [sq]
  rw [hn, Nat.cast_pow] at hlow
  have hw := weight_pos hc
  have hu : Real.log Z ≤ ((h : ℝ) ^ 2) ^ 2 *
      (Real.log (weight d c) + d * Real.log h) := by
    have hu' : (Z : ℝ) ≤ ((weight d c * h ^ d) ^ ((h ^ 2) ^ 2) : ℕ) := by
      exact_mod_cast hZu
    have hz' : 0 < (Z : ℝ) := by exact_mod_cast hZ
    have ht := Real.log_le_log hz' hu'
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Nat.cast_pow, Nat.cast_pow] at ht
    exact ht
  apply le_of_mul_le_mul_left _ (show 0 < ((h : ℝ) ^ 2) ^ 2 by positivity)
  calc
    _ = (d : ℝ) * ((h : ℝ) ^ 2) ^ 2 * (∑ p ∈ S, Real.log p / p) := by ring
    _ ≤ _ := hlow
    _ ≤ (d : ℝ) * (h : ℝ) ^ 2 * (B * (h : ℝ) ^ 2) +
        ((h : ℝ) ^ 2) ^ 2 * (Real.log (weight d c) + d * Real.log h) :=
      add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) hu
    _ = _ := by ring

/-- Only the two numerical estimates on the splitting primes are assumed.
The argument itself supplies the rational root. -/
theorem rational_root {d h₀ : ℕ} {c : ℕ → ℤ} {B : ℝ} (hd : 0 < d) (hc : c d ≠ 0)
    (hgood : ∀ h : ℕ, h₀ ≤ h → ∃ S : Finset ℕ,
      (∀ p ∈ S, Nat.Prime p) ∧ (∀ p ∈ S, Split d c p) ∧
      (∑ p ∈ S, Real.log p) ≤ B * (h : ℝ) ^ 2 ∧
      2 * Real.log h - B ≤ ∑ p ∈ S, Real.log p / p) :
    ∃ z : ℚ, form d c z 1 = 0 := by
  by_contra! hr
  obtain ⟨h, hh⟩ := exists_nat_gt
    (max (h₀ : ℝ) (Real.exp ((Real.log (weight d c) + 2 * d * B) / d)))
  have h0 : h₀ < h := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hh)
  have hpos : 0 < h := Nat.zero_lt_of_lt h0
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hlog := (div_lt_iff₀ hd').mp ((Real.lt_log_iff_exp_lt (by positivity : 0 < (h : ℝ))).mpr
    (lt_of_le_of_lt (le_max_right _ _) hh))
  obtain ⟨S, hp, hs, hm, hl⟩ := hgood h h0.le
  have hle := (mul_le_mul_of_nonneg_left hl hd'.le).trans (grid_bound hpos hc hr hp hs hm)
  linarith

/-! The denominator budget supplies exactly the prime sums needed above. -/

private noncomputable def correction (x : ℝ) := (2 + Real.log x) / x

private theorem log_correction (x : ℝ) (hx : 2 ≤ x) :
    Real.log x / (x - 1) - Real.log x / x ≤ correction (x - 1) - correction x := by
  have h₁ : 0 < x - 1 := by linarith
  have h₂ : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos h₂ h₁)
  rw [Real.log_div h₂.ne' h₁.ne'] at h
  have hh : x * (Real.log x - Real.log (x - 1)) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left h h₂.le).trans ?_
    field_simp
    linarith
  unfold correction
  field_simp
  linarith

theorem correction_bound {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ)
    (hs : S ⊆ Ioc 1 n) :
    (∑ p ∈ S, Real.log p / ((p : ℝ) - 1)) ≤ (∑ p ∈ S, Real.log p / p) + 2 := by
  let f (p : ℕ) := correction ((p : ℝ) - 1) - correction p
  have htel (m : ℕ) (hm : 1 ≤ m) : (∑ p ∈ Ioc 1 m, f p) = 2 - correction m := by
    induction m, hm using Nat.le_induction with
    | base => simp [correction]
    | succ m hm ih =>
      rw [sum_Ioc_succ_top hm, ih]
      simp only [f, Nat.cast_succ, add_sub_cancel_right]
      ring
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 ≤ correction n := div_nonneg (by linarith [Real.log_nonneg hn']) (by positivity)
  rw [← sub_le_iff_le_add', ← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ S, f p := by
      apply sum_le_sum
      intro p hp
      exact log_correction _ (by exact_mod_cast (mem_Ioc.mp (hs hp)).1)
    _ ≤ ∑ p ∈ Ioc 1 n, f p := by
      refine sum_le_sum_of_subset_of_nonneg hs ?_
      intro p hp _
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Ioc.mp hp).1
      apply le_trans _ (log_correction _ h2)
      apply sub_nonneg.mpr
      exact div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by linarith) (by linarith)
    _ ≤ 2 := by rw [htel n hn]; linarith

theorem log_decomp {N : ℕ} (hN : N ≠ 0) :
    Real.log N = ∑ p ∈ N.primeFactors, (N.factorization p : ℝ) * Real.log p := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN, Nat.cast_prod]
  rw [Real.log_prod]
  · simp only [Nat.cast_pow, Real.log_pow]
  · intro p hp
    exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

def good (n D : ℕ) := n.factorial.primeFactors.filter fun p =>
  D.factorization p < n.factorial.factorization p

theorem good_prime {n D p : ℕ} (hp : p ∈ good n D) :
    p.Prime ∧ p ≤ n ∧ D.factorization p < n.factorial.factorization p := by
  obtain ⟨hq, hv⟩ := mem_filter.mp hp
  have h := Nat.prime_of_mem_primeFactors hq
  exact ⟨h, h.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hq), hv⟩

/-- Compare the factorial against a common denominator, with no prime number theorem. -/
theorem good_mass {n D : ℕ} (hn : 0 < n) (hD : D ≠ 0) {C : ℝ}
    (hbound : Real.log D ≤ C * n) :
    Real.log n - C - 3 ≤ ∑ p ∈ good n D, Real.log p / p := by
  let bad := n.factorial.primeFactors.filter fun p =>
    ¬ D.factorization p < n.factorial.factorization p
  have hb : bad ⊆ D.primeFactors := by
    intro p hp
    obtain ⟨hq, hv⟩ := mem_filter.mp hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hq ⊢
    omega
  have hbad : (∑ p ∈ bad, (n.factorial.factorization p : ℝ) * Real.log p) ≤ Real.log D := by
    rw [log_decomp hD]
    calc
      _ ≤ ∑ p ∈ bad, (D.factorization p : ℝ) * Real.log p := by
        apply sum_le_sum
        intro p hp
        apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
        exact_mod_cast le_of_not_gt (mem_filter.mp hp).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hb fun p _ _ =>
        mul_nonneg (by positivity) (Real.log_natCast_nonneg p)
  have hgood : (∑ p ∈ good n D, (n.factorial.factorization p : ℝ) * Real.log p) ≤
      (n : ℝ) * ((∑ p ∈ good n D, Real.log p / p) + 2) := by
    have hs : good n D ⊆ Ioc 1 n := by
      intro p hp
      exact mem_Ioc.mpr ⟨(good_prime hp).1.one_lt, (good_prime hp).2.1⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (correction_bound hn _ hs) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hp' := (good_prime hp).1
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
    have hv : (n.factorial.factorization p : ℝ) ≤ (n : ℝ) / (p - 1 : ℝ) := by
      apply (le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1)).mpr
      have hnat := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hp'.one_lt)).mp
        (Nat.factorization_factorial_le_div_pred hp' n)
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp'.one_lt.le]
      exact_mod_cast hnat
    convert mul_le_mul_of_nonneg_right hv (Real.log_natCast_nonneg p) using 1
    ring
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have he := Real.log_le_log (div_pos (pow_pos hn' n) hf)
    (Real.pow_div_factorial_le_exp _ hn'.le n)
  rw [Real.log_exp, Real.log_div (pow_pos hn' n).ne' hf.ne', Real.log_pow,
    log_decomp n.factorial_ne_zero, ← sum_filter_add_sum_filter_not _
      (fun p => D.factorization p < n.factorial.factorization p)] at he
  unfold good at *
  unfold bad at *
  apply le_of_mul_le_mul_left _ hn'
  linarith

/-- A finite exceptional initial segment of primes is permitted. -/
theorem rational_root_of_denominators {d n₀ A : ℕ} {c : ℕ → ℤ} {C : ℝ}
    (hd : 0 < d) (hc : c d ≠ 0)
    (hden : ∀ n : ℕ, n₀ ≤ n → ∃ D : ℕ, D ≠ 0 ∧ Real.log D ≤ C * n ∧
      ∀ p : ℕ, p.Prime → A < p → p ≤ n →
        D.factorization p < n.factorial.factorization p → Split d c p) :
    ∃ z : ℚ, form d c z 1 = 0 := by
  let R := ∑ p ∈ Ioc 0 A, Real.log p / p
  let B := max (Real.log 4) (C + 3 + R)
  apply rational_root (h₀ := n₀ + 1) (B := B) hd hc
  intro h hh
  have hpos : 0 < h := by omega
  have hsq : n₀ ≤ h ^ 2 := by nlinarith
  obtain ⟨D, hD, hbound, hsplit⟩ := hden (h ^ 2) hsq
  let S := (good (h ^ 2) D).filter (fun p => A < p)
  refine ⟨S, fun p hp => (good_prime (mem_filter.mp hp).1).1, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hq, hA⟩ := mem_filter.mp hp
    obtain ⟨hp', hle, hv⟩ := good_prime hq
    exact hsplit p hp' hA hle hv
  · have ht := Chebyshev.theta_le_log4_mul_x
      (show 0 ≤ ((h ^ 2 : ℕ) : ℝ) by positivity)
    rw [Chebyshev.theta, Nat.floor_natCast, Nat.cast_pow] at ht
    refine le_trans ?_ (ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => Real.log_natCast_nonneg p)
    intro p hp
    obtain ⟨hp', hle, _⟩ := good_prime (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp'.pos, hle⟩, hp'⟩
  · have hr : (∑ p ∈ good (h ^ 2) D with ¬ A < p, Real.log p / p) ≤ R := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ =>
        div_nonneg (Real.log_natCast_nonneg p) (by positivity))
      intro p hp
      exact mem_Ioc.mpr ⟨(good_prime (mem_filter.mp hp).1).1.pos, le_of_not_gt (mem_filter.mp hp).2⟩
    have hg := good_mass (pow_pos hpos 2) hD hbound
    rw [Nat.cast_pow, Real.log_pow, ← sum_filter_add_sum_filter_not _ (fun p => A < p)] at hg
    norm_num only [Nat.cast_ofNat] at hg
    have hB : C + 3 + R ≤ B := le_max_right _ _
    unfold S
    linarith

/-! Pass from the modular splitting of H to its splitting over the rationals.
This Lean bridge uses Mathlib's Sylvester resultant for a Bézout identity.
On paper, clearing the denominators in the Euclidean algorithm also suffices. -/

open Polynomial

theorem form_eval {R : Type*} [CommRing R] (g : ℤ[X]) (z : R) :
    form g.natDegree g.coeff z 1 = (g.map (Int.castRingHom R)).eval z := by
  rw [← eval₂_eq_eval_map, eval₂_eq_sum_range]
  simp [form]

private theorem large_cast {a : ℤ} {p : ℕ} (ha : a ≠ 0) (hp : a.natAbs < p) :
    (a : ZMod p) ≠ 0 := by
  intro he
  have h := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he) ha
  exact hp.not_ge (by simpa using h)

theorem distinct_roots {g : ℤ[X]} (hd : 0 < g.natDegree)
    (hq : Irreducible (g.map (Int.castRingHom ℚ))) :
    ∃ A : ℕ, ∀ p : ℕ, p.Prime → A < p →
      (g.map (Int.castRingHom (ZMod p))).Splits → Split g.natDegree g.coeff p := by
  have hg : g ≠ 0 := by intro h; simp [h] at hd
  let R := resultant g g.derivative
  have hR : R ≠ 0 := by
    intro h
    have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
    have hs := resultant_ne_zero _ _ ((separable_def _).mp hq.separable)
    rw [derivative_map, natDegree_map_eq_of_injective hinj,
      natDegree_map_eq_of_injective hinj, resultant_map_map] at hs
    exact hs (by rw [show resultant g g.derivative = 0 from h, map_zero])
  obtain ⟨u, v, _, _, huv⟩ := exists_mul_add_mul_eq_C_resultant g g.derivative
    le_rfl le_rfl (Or.inl hd.ne')
  refine ⟨max g.leadingCoeff.natAbs R.natAbs, ?_⟩
  intro p hp hbig hs
  let _ : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  let G := g.map f
  have hdeg : G.natDegree = g.natDegree := natDegree_map_eq_iff.mpr
    (Or.inl (large_cast (leadingCoeff_ne_zero.mpr hg) ((le_max_left _ _).trans_lt hbig)))
  have hG : G ≠ 0 := by intro h; rw [h, natDegree_zero] at hdeg; omega
  have hR' : f R ≠ 0 := large_cast hR ((le_max_right _ _).trans_lt hbig)
  have hsep : G.Separable := by
    have hh := congrArg (Polynomial.map f) huv
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C,
      ← derivative_map] at hh
    apply (separable_def' G).mpr
    refine ⟨C (f R)⁻¹ * u.map f, C (f R)⁻¹ * v.map f, ?_⟩
    change G * u.map f + G.derivative * v.map f = C (f R) at hh
    rw [mul_assoc, mul_assoc, mul_comm (u.map f), mul_comm (v.map f),
      ← mul_add, hh, ← map_mul, inv_mul_cancel₀ hR', map_one]
  let T := G.roots.toFinset
  have hcard : Fintype.card T = g.natDegree := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      ← hs.natDegree_eq_card_roots]
    exact hdeg
  let e : Fin g.natDegree ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, ?_⟩
  intro i
  rw [form_eval]
  exact (Polynomial.mem_roots hG).mp (Multiset.mem_toFinset.mp (e i).property)

/-- From the modular splitting hypothesis for H itself, deduce rational
splitting, allowing repeated roots and arbitrary nonzero leading coefficient. -/
theorem splits_of_denominators {H : ℤ[X]} {n₀ A : ℕ} {B : ℝ}
    (hden : ∀ n : ℕ, n₀ ≤ n → ∃ D : ℕ, D ≠ 0 ∧ Real.log D ≤ B * n ∧
      ∀ p : ℕ, p.Prime → A < p → p ≤ n →
        D.factorization p < n.factorial.factorization p →
        H.map (Int.castRingHom (ZMod p)) ≠ 0 ∧ (H.map (Int.castRingHom (ZMod p))).Splits) :
    (H.map (Int.castRingHom ℚ)).Splits := by
  have factor (g : ℤ[X]) (hir : Irreducible g) (hdiv : g ∣ H) :
      (g.map (Int.castRingHom ℚ)).Splits := by
    by_cases hd : g.natDegree = 0
    · exact Splits.of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (natDegree_map_le.trans hd.le))
    have hq := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (hir.isPrimitive hd)).mp hir
    obtain ⟨A', hA'⟩ := distinct_roots (Nat.pos_of_ne_zero hd) hq
    have hc : g.coeff g.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hir.ne_zero
    have hroot : ∃ z : ℚ, form g.natDegree g.coeff z 1 = 0 := by
      apply rational_root_of_denominators (n₀ := n₀) (A := max A A') (C := B)
        (Nat.pos_of_ne_zero hd) hc
      intro n hn
      obtain ⟨D, hd', he, hsplit⟩ := hden n hn
      refine ⟨D, hd', he, ?_⟩
      intro p hp hlarge hpn hv
      let _ : Fact p.Prime := ⟨hp⟩
      obtain ⟨hH, hs⟩ := hsplit p hp ((le_max_left _ _).trans_lt hlarge) hpn hv
      exact hA' p hp ((le_max_right _ _).trans_lt hlarge)
        (hs.of_dvd hH (Polynomial.map_dvd _ hdiv))
    obtain ⟨z, hz⟩ := hroot
    rw [form_eval] at hz
    exact Splits.of_degree_eq_one (degree_eq_one_of_irreducible_of_root hq (x := z) hz)
  suffices ∀ g : ℤ[X], g ∣ H → (g.map (Int.castRingHom ℚ)).Splits from this H dvd_rfl
  intro g
  induction g using WfDvdMonoid.induction_on_irreducible with
  | zero => intro _; rw [Polynomial.map_zero]; exact Splits.zero
  | unit u hu =>
    intro _
    apply Splits.of_natDegree_eq_zero
    exact Nat.eq_zero_of_le_zero (natDegree_map_le.trans (natDegree_eq_zero_of_isUnit hu).le)
  | mul a i _ hi ih =>
    intro hm
    rw [Polynomial.map_mul]
    exact (factor i hi ((dvd_mul_right i a).trans hm)).mul (ih ((dvd_mul_left a i).trans hm))

#print axioms hits_dvd
#print axioms collision_count
#print axioms per_prime
#print axioms log_lower
#print axioms grid_product
#print axioms grid_bound
#print axioms rational_root
#print axioms good_mass
#print axioms rational_root_of_denominators
#print axioms distinct_roots
#print axioms splits_of_denominators

end DirectionSeven.Grid
