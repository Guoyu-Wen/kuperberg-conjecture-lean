import Mathlib

/-!
Direction seven.  A triangular Newton transform at a minimal nonzero minor.
The untransformed rows supply all prime factors, including primes at most R.
This file is independent of the existing Kuperberg and Ruzsa developments.
-/

namespace DirectionSeven.Rows

open Finset
open scoped Classical

variable {d : ℕ}

def coeff (a : ℕ → ℤ) (k : ℕ) : ℤ := ((fwdDiff (1 : ℕ))^[k] a) 0

def Periods (P : Set ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∈ P → ∀ n : ℕ, (p : ℤ) ∣ a (n + p) - a n

/-- The expansion of a shift by p isolates the two endpoint terms. -/
theorem coeff_dvd {P : Set ℕ} {a : ℕ → ℤ} (ha : Periods P a)
    {p : ℕ} (hp : p.Prime) (hP : p ∈ P) {k : ℕ} (hk : p ≤ k) :
    (p : ℤ) ∣ coeff a k := by
  suffices ∀ n, (p : ℤ) ∣ ((fwdDiff (1 : ℕ))^[k] a) n from this 0
  induction k, hk using Nat.le_induction with
  | base =>
    intro n
    let t (i : ℕ) := (p.choose i : ℤ) * ((fwdDiff (1 : ℕ))^[i] a) n
    have hs : a (n + p) = ∑ i ∈ range (p + 1), t i := by
      simpa only [t, nsmul_eq_mul, smul_eq_mul, mul_one] using
        shift_eq_sum_fwdDiff_iter (1 : ℕ) a p n
    have h : (p : ℤ) ∣ (∑ i ∈ range p, t i) - a n := by
      rw [← add_sum_erase _ _ (mem_range.mpr hp.pos : 0 ∈ range p)]
      have hz : t 0 = a n := by simp [t]
      rw [hz, add_sub_cancel_left]
      apply dvd_sum
      intro i hi
      obtain ⟨hi0, hip⟩ := mem_erase.mp hi
      apply dvd_mul_of_dvd_left
      exact_mod_cast hp.dvd_choose_self hi0 (mem_range.mp hip)
    have h' := ha p hp hP n
    rw [hs, sum_range_succ, add_sub_right_comm] at h'
    have ht : t p = ((fwdDiff (1 : ℕ))^[p] a) n := by simp [t]
    rw [← ht]
    exact (dvd_add_right h).mp h'
  | succ k _ ih =>
    intro n
    rw [Function.iterate_succ_apply']
    exact dvd_sub (ih (n + 1)) (ih n)

/-- The first R rows encode negative positions. The tail starts at row R. -/
def raw (R : ℕ) (b : ℕ → ℤ) (s : Fin d → ℕ) (w : Fin d → ℕ → ℤ)
    (v : ℕ) (j : Fin d) : ℤ :=
  if R ≤ v + s j then w j (v + s j - R) * b (v + s j - R) else 0

def indices (R v : ℕ) : Finset ℕ :=
  if v < R then {v} else (range (v - R + 1)).image (R + ·)

def transform (R : ℕ) (V : ℕ → Fin d → ℤ) (v : ℕ) : Fin d → ℤ :=
  ∑ k ∈ indices R v, ((v - R).choose (k - R) : ℤ) • V k

theorem transform_head (R : ℕ) (V : ℕ → Fin d → ℤ) {v : ℕ} (hv : v < R) :
    transform R V v = V v := by
  simp [transform, indices, hv]

theorem transform_tail (R : ℕ) (V : ℕ → Fin d → ℤ) (n : ℕ) (j : Fin d) :
    transform R V (R + n) j =
      ∑ k ∈ range (n + 1), (n.choose k : ℤ) * V (R + k) j := by
  unfold transform indices
  rw [ite_eq_right (by omega), sum_image (by exact (add_right_injective R).injOn)]
  simp

def minor (V : ℕ → Fin d → ℤ) (m : Fin d → ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i => V (m i)

def Minimal (V : ℕ → Fin d → ℤ) (m : Fin d → ℕ) : Prop :=
  ∀ k : Fin d → ℕ, (∑ i, k i) < (∑ i, m i) → (minor V k).det = 0

private theorem index_le {R v k : ℕ} (h : k ∈ indices R v) : k ≤ v := by
  unfold indices at h
  split at h
  · exact le_of_eq (mem_singleton.mp h)
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    have := mem_range.mp hi
    omega

private theorem index_self (R v : ℕ) : v ∈ indices R v := by
  unfold indices
  split
  · exact mem_singleton_self _
  · exact mem_image.mpr ⟨v - R, mem_range.mpr (by omega), by omega⟩

/-- Multilinearity kills every term with even one earlier row. -/
theorem transform_det (R : ℕ) {V : ℕ → Fin d → ℤ} {m : Fin d → ℕ}
    (hmin : Minimal V m) :
    (minor (transform R V) m).det = (minor V m).det := by
  let f := (Matrix.detRowAlternating (n := Fin d) (R := ℤ)).toMultilinearMap
  let c (i : Fin d) (k : ℕ) : ℤ := (m i - R).choose (k - R)
  let g (i : Fin d) (k : ℕ) := c i k • V k
  let A (i : Fin d) := indices R (m i)
  change f (fun i => ∑ k ∈ A i, g i k) = _
  rw [MultilinearMap.map_sum_finset (α := fun _ => ℕ) f g A, sum_eq_single m]
  · simp [g, c]
    rfl
  · intro k hk hne
    have hle (i : Fin d) : k i ≤ m i := index_le (Fintype.mem_piFinset.mp hk i)
    have hlt : (∑ i, k i) < ∑ i, m i := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      exact sum_lt_sum (fun j _ => hle j) ⟨i, mem_univ _, lt_of_le_of_ne (hle i) hi⟩
    change f (fun i => c i (k i) • V (k i)) = _
    rw [MultilinearMap.map_smul_univ]
    change _ • (minor V k).det = _
    rw [hmin k hlt, smul_zero]
  · exact fun h => False.elim (h (Fintype.mem_piFinset.mpr fun i => index_self R (m i)))

theorem exists_minimal {V : ℕ → Fin d → ℤ}
    (h : ∃ k, (minor V k).det ≠ 0) :
    ∃ m, Minimal V m ∧ (minor V m).det ≠ 0 := by
  have hex : ∃ t : ℕ, ∃ k, (∑ i, k i) = t ∧ (minor V k).det ≠ 0 := by
    obtain ⟨k, hk⟩ := h
    exact ⟨_, k, rfl, hk⟩
  obtain ⟨m, hm, hne⟩ := Nat.find_spec hex
  refine ⟨m, ?_, hne⟩
  intro k hk
  rw [hm] at hk
  by_contra hdet
  exact Nat.find_min hex hk ⟨k, rfl, hdet⟩

noncomputable def primes (P : Set ℕ) (t : ℕ) : Finset ℕ :=
  (range (t + 1)).filter (fun p => p.Prime ∧ p ∈ P)

noncomputable def theta (P : Set ℕ) (t : ℕ) : ℝ :=
  ∑ p ∈ primes P t, Real.log p

variable {P : Set ℕ} {a : ℕ → ℤ}

private theorem choose_period {p k : ℕ} (hp : p.Prime) (hk : k < p) (n : ℕ) :
    (p : ℤ) ∣ ((n + p).choose k : ℤ) - (n.choose k : ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h (m : ℕ) : (m.choose k : ℤ) ≡ ((m % p).choose k : ℤ) [ZMOD (p : ℤ)] := by
    simpa only [Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk, Nat.choose_zero_right,
      Nat.cast_one, mul_one] using
      (Choose.choose_modEq_choose_mod_mul_choose_div (p := p) (n := m) (k := k))
  rw [← Int.modEq_iff_dvd]
  exact (h n).trans (by simpa only [Nat.add_mod_right] using (h (n + p)).symm)

/-- The Newton-transformed tail is periodic modulo every selected prime,
even when the shift or the binomial degree is greater than that prime. -/
theorem transform_period (ha : Periods P a) (R : ℕ)
    (s : Fin d → ℕ) (w : Fin d → ℕ → ℤ) (j : Fin d) :
    Periods P (fun n => transform R (raw R (coeff a) s w) (R + n) j) := by
  intro p hp hP n
  let x (k : ℕ) := raw R (coeff a) s w (R + k) j
  have he : (∑ k ∈ range (n + 1), (n.choose k : ℤ) * x k) =
      ∑ k ∈ range (n + p + 1), (n.choose k : ℤ) * x k := by
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    rw [mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega : n < k), Nat.cast_zero, zero_mul]
  simp only [transform_tail]
  change (p : ℤ) ∣ (∑ k ∈ range (n + p + 1), ((n + p).choose k : ℤ) * x k) -
      (∑ k ∈ range (n + 1), (n.choose k : ℤ) * x k)
  rw [he, ← sum_sub_distrib]
  apply dvd_sum
  intro k _
  rw [← sub_mul]
  rcases lt_or_ge k p with hk | hk
  · exact dvd_mul_of_dvd_left (choose_period hp hk n) _
  · apply dvd_mul_of_dvd_right
    unfold x raw
    rw [ite_eq_left (by omega)]
    exact dvd_mul_of_dvd_right (coeff_dvd ha hp hP (by omega)) _

theorem raw_dvd (ha : Periods P a) (R : ℕ)
    (s : Fin d → ℕ) (w : Fin d → ℕ → ℤ) (v : ℕ) (j : Fin d) :
    (∏ p ∈ primes P (v - R), (p : ℤ)) ∣ raw R (coeff a) s w v j := by
  refine prod_dvd_of_coprime ?_ ?_
  · intro p hp q hq hpq
    exact ((Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1).mpr hpq).isCoprime
  · intro p hp
    obtain ⟨ht, hp, hP⟩ := mem_filter.mp hp
    have hlt := mem_range.mp ht
    unfold raw
    split
    · exact dvd_mul_of_dvd_right (coeff_dvd ha hp hP (by omega)) _
    · exact dvd_zero _

/-- The determinant is divisible by the product for all rows together.
The individual row factors need not be coprime to one another. -/
theorem transform_det_dvd (ha : Periods P a) (R : ℕ)
    (s : Fin d → ℕ) (w : Fin d → ℕ → ℤ) {m : Fin d → ℕ}
    (hmin : Minimal (raw R (coeff a) s w) m) :
    (∏ i, ∏ p ∈ primes P (m i - R), (p : ℤ)) ∣
      (minor (transform R (raw R (coeff a) s w)) m).det := by
  rw [transform_det R hmin]
  let z (i : Fin d) : ℤ := ∏ p ∈ primes P (m i - R), (p : ℤ)
  have hv (i j : Fin d) : z i ∣ raw R (coeff a) s w (m i) j := raw_dvd ha R s w (m i) j
  choose b hb using hv
  have he : minor (raw R (coeff a) s w) m =
      Matrix.of (fun i j => z i * (Matrix.of b) i j) := by
    ext i j
    exact hb i j
  change (∏ i, z i) ∣ _
  rw [he, Matrix.det_mul_column]
  exact dvd_mul_right _ _

private theorem prime_pos (P : Set ℕ) (t : ℕ) (p : ℕ) (hp : p ∈ primes P t) :
    0 < (p : ℝ) := by
  exact_mod_cast (mem_filter.mp hp).2.1.pos

/-- The determinant bound with no loss of any primes up to R. -/
theorem sum_theta_le_log_det (ha : Periods P a) (R : ℕ)
    (s : Fin d → ℕ) (w : Fin d → ℕ → ℤ) {m : Fin d → ℕ}
    (hmin : Minimal (raw R (coeff a) s w) m)
    (hne : (minor (raw R (coeff a) s w) m).det ≠ 0) :
    (∑ i, theta P (m i - R)) ≤
      Real.log |((minor (transform R (raw R (coeff a) s w)) m).det : ℝ)| := by
  have hne' := (transform_det R hmin).trans_ne hne
  have hd := transform_det_dvd ha R s w hmin
  have hlo := (Int.cast_le (R := ℝ)).mpr
    (Int.le_of_dvd (abs_pos.mpr hne') ((dvd_abs _ _).mpr hd))
  simp only [Int.cast_prod, Int.cast_natCast, Int.cast_abs] at hlo
  have hpos (i : Fin d) : 0 < ∏ p ∈ primes P (m i - R), (p : ℝ) :=
    prod_pos (prime_pos P _)
  have hlog := Real.log_le_log (prod_pos (fun i _ => hpos i)) hlo
  rw [Real.log_prod (fun i _ => (hpos i).ne')] at hlog
  refine le_trans (le_of_eq ?_) hlog
  refine sum_congr rfl ?_
  intro i _
  exact (Real.log_prod (fun p hp => (prime_pos P (m i - R) p hp).ne')).symm

/-- A uniform affine lower bound for theta suffices even with oscillating density. -/
theorem affine_le_log_det (ha : Periods P a) (R : ℕ)
    (s : Fin d → ℕ) (w : Fin d → ℕ → ℤ) {m : Fin d → ℕ}
    (hmin : Minimal (raw R (coeff a) s w) m)
    (hne : (minor (raw R (coeff a) s w) m).det ≠ 0)
    {u A : ℝ} (hu : 0 ≤ u) (hlo : ∀ t : ℕ, u * t - A ≤ theta P t) :
    u * (∑ i, (m i : ℝ)) - (u * R + A) * d ≤
      Real.log |((minor (transform R (raw R (coeff a) s w)) m).det : ℝ)| := by
  refine le_trans ?_ (sum_theta_le_log_det ha R s w hmin hne)
  calc
    _ = ∑ i, (u * (m i : ℝ) - (u * R + A)) := by
      rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have hm : (m i : ℝ) ≤ ((m i - R : ℕ) : ℝ) + R := by
        exact_mod_cast (by omega : m i ≤ m i - R + R)
      exact le_trans (by linarith [mul_le_mul_of_nonneg_left hm hu]) (hlo (m i - R))

open Filter

/-- One constant works simultaneously for every d, R, shift, weight, and minor. -/
theorem liminf_log_bound (ha : Periods P a) {u : ℝ} (hu : 0 ≤ u)
    (hd : u < liminf (fun n : ℕ => theta P n / n) atTop) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (d R : ℕ) (s : Fin d → ℕ) (w : Fin d → ℕ → ℤ)
      (m : Fin d → ℕ), Minimal (raw R (coeff a) s w) m →
      (minor (raw R (coeff a) s w) m).det ≠ 0 →
      u * (∑ i, (m i : ℝ)) - (u * R + A) * d ≤
        Real.log |((minor (transform R (raw R (coeff a) s w)) m).det : ℝ)| := by
  have hn (n : ℕ) : 0 ≤ theta P n := by
    refine sum_nonneg fun p hp => Real.log_nonneg ?_
    exact_mod_cast (mem_filter.mp hp).2.1.one_le
  have hb : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => theta P n / n) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n =>
      div_nonneg (hn n) (Nat.cast_nonneg n))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_lt_of_lt_liminf hd hb).and (eventually_gt_atTop (0 : ℕ)))
  refine ⟨u * N, by positivity, ?_⟩
  intro d R s w m hmin hne
  refine affine_le_log_det ha R s w hmin hne hu ?_
  intro n
  rcases le_total N n with h | h
  · obtain ⟨hl, hpos⟩ := hN n h
    have hlt := (lt_div_iff₀ (by exact_mod_cast hpos : (0 : ℝ) < n)).mp hl
    exact (sub_le_self _ (by positivity)).trans hlt.le
  · exact (sub_nonpos.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hu)).trans (hn n)

/-- Independence is tested on all natural row indices, without a prefix bound. -/
def Independent (V : ℕ → Fin d → ℤ) : Prop :=
  LinearIndependent ℚ (fun j : Fin d => fun n : ℕ => (V n j : ℚ))

/-- Choose a basis of the row space. A column relation on those rows would
annihilate the whole row space, contradicting the original independence. -/
theorem independent_minimal {V : ℕ → Fin d → ℤ} (hV : Independent V) :
    ∃ m, Minimal V m ∧ (minor V m).det ≠ 0 := by
  let r (n : ℕ) (j : Fin d) : ℚ := V n j
  obtain ⟨α, k, _, hs, hi⟩ := exists_linearIndependent' ℚ r
  let _ : Finite α := hi.finite
  let _ : Fintype α := Fintype.ofFinite _
  have hc : LinearIndependent ℚ (fun j : Fin d => fun i : α => r (k i) j) := by
    refine Fintype.linearIndependent_iff.mpr fun c he => ?_
    apply Fintype.linearIndependent_iff.mp hV c
    funext n
    have hn : r n ∈ Submodule.span ℚ (Set.range (r ∘ k)) := by
      rw [hs]
      exact Submodule.subset_span ⟨n, rfl⟩
    have hz : ∀ x ∈ Submodule.span ℚ (Set.range (r ∘ k)), ∑ j, c j * x j = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i,rfl⟩ := hy
        simpa [Finset.sum_apply] using congrFun he i
      | zero => simp
      | add y z _ _ hy hz => simp [mul_add, sum_add_distrib, hy, hz]
      | smul t y _ hy =>
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (c _) t, ← mul_sum, hy, mul_zero]
    simpa [Finset.sum_apply, r] using hz _ hn
  have hcard : Fintype.card α = d := by
    apply le_antisymm
    · simpa [Module.finrank_pi] using hi.fintype_card_le_finrank
    · simpa [Module.finrank_pi] using hc.fintype_card_le_finrank
  let e : Fin d ≃ α := (Fintype.equivFinOfCardEq hcard).symm
  let m := k ∘ e
  refine exists_minimal ⟨m, ?_⟩
  have hrow : LinearIndependent ℚ ((Int.castRingHom ℚ).mapMatrix (minor V m)).row :=
    hi.comp e e.injective
  have hn := ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hrow)).ne_zero
  rw [← RingHom.map_det] at hn
  exact fun hz => hn (by rw [hz, map_zero])

private theorem distinct_sum (s : Finset ℕ) :
    s.card * s.card ≤ 2 * (∑ i ∈ s, i) + s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hnot : a ∉ s := fun h => (lt_irrefl a) (ha a h)
    have hle : s.card ≤ a := by
      rw [← card_range a]
      exact card_le_card (fun i hi => mem_range.mpr (ha i hi))
    rw [card_insert_of_notMem hnot, sum_insert hnot]
    nlinarith

/-- Distinct nonnegative labels have sum at least d(d−1)/2. -/
theorem distinct_minor {V : ℕ → Fin d → ℤ} {m : Fin d → ℕ}
    (hne : (minor V m).det ≠ 0) :
    (d : ℝ) * d ≤ 2 * (∑ i, (m i : ℝ)) + d := by
  have hi : Function.Injective m := by
    intro i j he
    by_contra h
    exact hne (Matrix.det_zero_of_row_eq h (by funext k; simp [minor, he]))
  have hs := distinct_sum (univ.image m)
  rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin, sum_image hi.injOn] at hs
  exact_mod_cast hs

/-- Estimate each term of the determinant expansion with the same row bounds. -/
theorem det_log_upper {V : ℕ → Fin d → ℤ} {m : Fin d → ℕ} {C w : ℝ}
    {R : ℕ} (hne : (minor V m).det ≠ 0)
    (he : ∀ n j, |(V n j : ℝ)| ≤ Real.exp (C * R + w * n)) :
    Real.log |((minor V m).det : ℝ)| ≤
      w * (∑ i, (m i : ℝ)) + C * R * d + Real.log (d.factorial : ℝ) := by
  let f (i : Fin d) := Real.exp (C * R + w * m i)
  have hb : |((minor V m).det : ℝ)| ≤ (d.factorial : ℝ) * ∏ i, f i := by
    let M := (Int.castRingHom ℝ).mapMatrix (minor V m)
    rw [show ((minor V m).det : ℝ) = M.det from (Int.castRingHom ℝ).map_det _]
    rw [← Matrix.det_transpose, Matrix.det_apply]
    let ab : AbsoluteValue ℝ ℝ := AbsoluteValue.abs
    refine le_trans (ab.sum_le _ _) ?_
    calc
      _ ≤ ∑ _ : Equiv.Perm (Fin d), ∏ i, f i := by
        apply sum_le_sum
        intro σ _
        rw [ab.map_units_int_smul, ab.map_prod]
        exact prod_le_prod₀ (fun _ _ => ab.nonneg _) (fun i _ => he (m i) (σ i))
      _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]
  have hp : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hf (i : Fin d) : 0 < f i := Real.exp_pos _
  have h := Real.log_le_log (abs_pos.mpr (by exact_mod_cast hne)) hb
  rw [Real.log_mul hp.ne' (prod_pos (fun i _ => hf i)).ne',
    Real.log_prod (fun i _ => (hf i).ne')] at h
  simp only [f, Real.log_exp, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  linarith

private theorem factorial_estimate (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Real.log (d.factorial : ℝ) ≤ δ * ((d : ℝ) * d) + |Real.log δ| * d := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · simp [hd]
  have hpos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hl := Real.log_le_sub_one_of_pos (mul_pos hδ hpos)
  rw [Real.log_mul hδ.ne' hpos.ne'] at hl
  have h1 : Real.log d ≤ δ * d + |Real.log δ| := by
    linarith [neg_le_abs (Real.log δ)]
  have hp : 0 < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hm : (d.factorial : ℝ) ≤ (d : ℝ)^d := by exact_mod_cast Nat.factorial_le_pow d
  refine (Real.log_le_log hp hm).trans ?_
  rw [Real.log_pow]
  linarith only [mul_le_mul_of_nonneg_left h1 hpos.le]

/-- Numerical absorption with constants independent of both the number of
columns and the size parameter. The empty minor is allowed. -/
theorem numeric_bounds {u w C A : ℝ} (hw : 0 ≤ w) (hwu : w < u)
    (hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∃ K B L : ℝ, 0 < K ∧ 0 < B ∧ 0 < L ∧
      ∀ (d : ℕ) (R S X : ℝ), 1 ≤ R → (d : ℝ) * d ≤ 2 * S + d →
        u * S - (u * R + A) * d ≤ X →
        X ≤ w * S + C * R * d + Real.log (d.factorial : ℝ) →
        (d : ℝ) ≤ K * R ∧ S ≤ B * R^2 ∧ X ≤ L * R^2 := by
  let δ := (u - w) / 4
  have hδ : 0 < δ := by unfold δ; linarith
  have hu : 0 < u := hw.trans_lt hwu
  let D := u + C + A + δ + |Real.log δ|
  have hD : 0 < D := by unfold D; positivity
  let b := D / (2 * δ)
  have hb : 0 < b := by unfold b; positivity
  let K := 2 * b + 1
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, b * K, (u * b + D) * K, hK, by positivity, by positivity, ?_⟩
  intro d R S X hR hdim hlo hhi
  have hR0 : 0 < R := by linarith
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hRd : (d : ℝ) ≤ R * d := le_mul_of_one_le_left hd hR
  have hfact := factorial_estimate d hδ
  have hδdim := mul_le_mul_of_nonneg_left hdim hδ.le
  have hcoef := mul_le_mul_of_nonneg_left hRd
    (show 0 ≤ A + δ + |Real.log δ| by positivity)
  have hgap : 4 * δ = u - w := by unfold δ; ring
  have hsmall : S ≤ b * R * d := by
    rw [show b * R * d = D * R * d / (2 * δ) by unfold b; ring]
    apply (le_div_iff₀ (by positivity : 0 < 2 * δ)).mpr
    unfold D
    linarith only [hlo, hhi, hfact, hδdim, hcoef, congrArg (fun t : ℝ => t * S) hgap]
  have hrank : (d : ℝ) ≤ K * R := by
    rcases hd.eq_or_lt with hzero | hpos
    · rw [← hzero]; positivity
    apply (mul_le_mul_iff_left₀ hpos).mp
    unfold K
    linarith only [hdim, hsmall, hRd]
  have hX : X ≤ (u * b + D) * R * d := by
    have hcoef' := mul_le_mul_of_nonneg_left hRd
      (show 0 ≤ δ + |Real.log δ| by positivity)
    have hnn : 0 ≤ S := by
      have hd2 : (d : ℝ) ≤ (d : ℝ) * d := by
        exact_mod_cast Nat.le_mul_self d
      linarith
    unfold D
    linarith only [hhi, hfact, hδdim, hcoef', congrArg (fun t : ℝ => t * S) hgap,
      mul_nonneg hδ.le hnn, mul_le_mul_of_nonneg_left hsmall hu.le,
      mul_nonneg (show 0 ≤ u + A by positivity) (show 0 ≤ R * d by positivity)]
  refine ⟨hrank, hsmall.trans ?_, hX.trans ?_⟩
  · calc
      _ ≤ b * R * (K * R) := mul_le_mul_of_nonneg_left hrank (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ (u * b + D) * R * (K * R) := mul_le_mul_of_nonneg_left hrank (by positivity)
      _ = _ := by ring

/-- Uniform bounds on every independent family with a common exponential
entry estimate after the Newton row transform. -/
theorem rank_and_minor (ha : Periods P a) {u w C : ℝ}
    (hw : 0 ≤ w) (hwu : w < u) (hC : 0 ≤ C)
    (hd : u < liminf (fun n : ℕ => theta P n / n) atTop) :
    ∃ K B L : ℝ, 0 < K ∧ 0 < B ∧ 0 < L ∧
      ∀ (d R : ℕ) (s : Fin d → ℕ) (wt : Fin d → ℕ → ℤ), 1 ≤ R →
        Independent (raw R (coeff a) s wt) →
        (∀ n j, |(transform R (raw R (coeff a) s wt) n j : ℝ)| ≤
          Real.exp (C * R + w * n)) →
        (d : ℝ) ≤ K * R ∧ ∃ m, Minimal (raw R (coeff a) s wt) m ∧
          (minor (raw R (coeff a) s wt) m).det ≠ 0 ∧
          (∑ i, (m i : ℝ)) ≤ B * (R : ℝ)^2 ∧
          Real.log |((minor (raw R (coeff a) s wt) m).det : ℝ)| ≤ L * (R : ℝ)^2 := by
  obtain ⟨A, hA, hlo⟩ := liminf_log_bound ha (hw.trans hwu.le) hd
  obtain ⟨K, B, L, hK, hB, hL, hnum⟩ := numeric_bounds hw hwu hC hA
  refine ⟨K, B, L, hK, hB, hL, ?_⟩
  intro d R s wt hR hind he
  obtain ⟨m, hmin, hne⟩ := independent_minimal hind
  have hne' := (transform_det R hmin).trans_ne hne
  obtain ⟨hrank, hsum, hdet⟩ := hnum d R _ _ (by exact_mod_cast hR)
    (distinct_minor hne) (hlo d R s wt m hmin hne) (det_log_upper hne' he)
  rw [transform_det R hmin] at hdet
  exact ⟨hrank, m, hmin, hne, hsum, hdet⟩

#print axioms coeff_dvd
#print axioms transform_period
#print axioms exists_minimal
#print axioms transform_det
#print axioms transform_det_dvd
#print axioms sum_theta_le_log_det
#print axioms affine_le_log_det
#print axioms liminf_log_bound
#print axioms independent_minimal
#print axioms distinct_minor
#print axioms det_log_upper
#print axioms numeric_bounds
#print axioms rank_and_minor

end DirectionSeven.Rows
