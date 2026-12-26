import Kuperberg.Rows
import Kuperberg.RecurrenceData

/-!
We use powers directly. Fix the number of powers first and absorb their finitely
many constants in the shift cutoff, which can be taken arbitrarily large.
The earlier local version credited Churui Shen's RuzsaStandalone.lean,
lines 1092ff, revision d3faece8142ece3ce8a99d5e1f3927209d3bdd4b, for the
estimate col_diff_bound. We retain its statement. The proof below is new:
expand all shifts and apply the binomial theorem before bounding the base.
-/
namespace DirectionSeven.Power
open Finset Filter Rows Tail
open scoped ENNReal

def bt (b : ℕ → ℤ) (n : ℕ) := ∑ k ∈ range (n+1), (n.choose k : ℤ) * b k

def wt (b : ℕ → ℤ) (j k : ℕ) : ℤ := (k:ℤ)^j * b k

theorem recover (a : ℕ → ℤ) : bt (initial a) = a := funext fun n => (newton a n).symm

theorem bt_step (b : ℕ → ℤ) (n : ℕ) :
    bt b (n+1) = bt b n + bt (fun k => b (k+1)) n := by
  unfold bt
  rw [sum_range_succ' (fun k => ((n+1).choose k : ℤ)*b k)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [sum_range_succ' (fun k => (n.choose k : ℤ)*b k)]
  rw [sum_range_succ (fun k => (n.choose (k+1) : ℤ)*b (k+1))]
  simp
  ring

theorem bt_shift (b : ℕ → ℤ) (s n : ℕ) :
    (fwdDiff 1)^[s] (bt b) n = bt (fun k => b (k+s)) n := by
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih, ih, bt_step, add_sub_cancel_left]
    simp [Nat.add_assoc, Nat.add_comm 1]

theorem bt_power (b : ℕ → ℤ) (j n : ℕ) :
    bt (wt b (j+1)) (n+1) = (n+1 : ℤ) * ((fwdDiff 1)^[1] (bt (wt b j)) n) := by
  rw [bt_shift]
  unfold bt
  rw [sum_range_succ', mul_sum]
  have hz : wt b (j+1) 0 = 0 := by simp [wt]
  rw [hz, mul_zero, add_zero]
  apply sum_congr rfl
  intro k _
  have h : (n+1 : ℤ) * n.choose k = ((n+1).choose (k+1) : ℤ) * (k+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  unfold wt
  rw [← mul_assoc (n+1:ℤ), h, pow_succ]
  push_cast
  ring

/-- The exact binomial majorant works for every real slope, including t < 0. -/
private theorem diff_binomial_majorant {a : ℕ → ℤ} {B t : ℝ}
    (hg : ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B + t * n)) (s n : ℕ) :
    |(((fwdDiff (1 : ℕ))^[s] a) n : ℝ)| ≤
      Real.exp (B + t*n) * (Real.exp t + 1)^s := by
  calc
    _ ≤ ∑ k ∈ range (s+1), (s.choose k : ℝ) * |(a (n+k) : ℝ)| := by
      rw [fwdDiff_iter_eq_sum_shift, Int.cast_sum]
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      apply sum_congr rfl
      intro k _
      simp [abs_mul, abs_pow]
    _ ≤ ∑ k ∈ range (s+1), (s.choose k : ℝ) * Real.exp (B + t*(n+k : ℕ)) :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hg (n+k)) (Nat.cast_nonneg _)
    _ = _ := by
      rw [add_pow, mul_sum]
      apply sum_congr rfl
      intro k _
      rw [Nat.cast_add, mul_add, ← add_assoc, Real.exp_add (B + t*n),
          Real.exp_mul_natCast, one_pow]
      ring

private theorem col_diff_bound {a : ℕ → ℤ} {B t : ℝ} (ht : 0 ≤ t)
    (hg : ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B + t * n)) (s n : ℕ) :
    |(((fwdDiff (1 : ℕ))^[s] a) n : ℝ)| ≤
      Real.exp (B + (1+t)*s + t*n) := by
  have hbase : Real.exp t + 1 ≤ Real.exp (1 + t) := by
    rw [Real.exp_add]
    calc
      _ ≤ (1+1) * Real.exp t := by linarith [Real.one_le_exp ht]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 1) (Real.exp_pos t).le
  refine (diff_binomial_majorant hg s n).trans ?_
  rw [add_right_comm B, Real.exp_add (B + t*n), Real.exp_mul_natCast]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase s)
    (Real.exp_pos _).le

#print axioms diff_binomial_majorant
#print axioms col_diff_bound

variable {a : ℕ → ℤ} {t w B : ℝ}

/-- Multiplication of the Newton coefficients by a fixed power preserves the open
exponential bound. The constant is allowed to depend on that power. -/
theorem growth (ht : 0 < t) (ha : ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B+t*n))
    (hw : t < w) (j : ℕ) :
    ∃ A : ℝ, ∀ n : ℕ, |(bt (wt (initial a) j) n : ℝ)| ≤ Real.exp (A+w*n) := by
  induction j generalizing w with
  | zero =>
    refine ⟨B,fun n => ?_⟩
    have h : wt (initial a) 0 = initial a := by funext k; simp [wt]
    rw [h, recover]
    exact (ha n).trans (Real.exp_le_exp.mpr (by gcongr))
  | succ j ih =>
    obtain ⟨v,hv,hvw⟩ := exists_between hw
    obtain ⟨A, hA⟩ := ih hv
    let δ := w-v
    have hd : 0 < δ := sub_pos.mpr hvw
    refine ⟨A + 1 + v - Real.log δ,fun n => ?_⟩
    cases n with
    | zero =>
      simp [bt, wt, Real.exp_nonneg]
    | succ n =>
      rw [bt_power, Int.cast_mul, abs_mul, Int.cast_add, Int.cast_natCast, Int.cast_one,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ n+1)]
      have hn : (n:ℝ)+1 ≤ Real.exp (δ*(n+1)-Real.log δ) := by
        rw [Real.exp_sub, Real.exp_log hd, le_div_iff₀ hd]
        linarith [Real.add_one_le_exp (δ*(n+1))]
      refine (mul_le_mul hn (col_diff_bound (ht.trans hv).le hA 1 n)
        (abs_nonneg _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      push_cast
      unfold δ
      linarith [ht.trans hv]

/-- Extended root limsup, with a finite prefix absorbed into B. -/
theorem envelope {β : ℝ} (hb : 0 < β)
    (hg : limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1/(n:ℝ))) atTop <
      ENNReal.ofReal (Real.exp β)) :
    ∃ B t : ℝ, 0 < t ∧ t < β ∧ ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B+t*n) := by
  obtain ⟨x,hx,hx'⟩ := exists_between hg
  have hxf : x ≠ ∞ := ne_of_lt (hx'.trans_le le_top)
  have hxlt : x.toReal < Real.exp β := by
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      (ENNReal.toReal_lt_toReal hxf ENNReal.ofReal_ne_top).mpr hx'
  obtain ⟨y,hy,hye⟩ := exists_between (max_lt (Real.one_lt_exp_iff.mpr hb) hxlt)
  obtain ⟨hy1,hxy⟩ := max_lt_iff.mp hy
  have hy0 : 0 < y := by linarith
  have htail : ∀ᶠ n : ℕ in atTop, |(a n : ℝ)| ≤ y^n := by
    filter_upwards [eventually_lt_of_limsup_lt hx, eventually_gt_atTop 0] with n hn hn0
    have h : |(a n : ℝ)| ^ ((n:ℝ)⁻¹) ≤ x.toReal := by
      simpa only [← ENNReal.toReal_rpow, ENNReal.toReal_natCast, Nat.cast_natAbs,
        Int.cast_abs, one_div] using ENNReal.toReal_mono hxf hn.le
    have he := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) (h.trans hxy.le) n
    rwa [Real.rpow_inv_natCast_pow (abs_nonneg _) hn0.ne'] at he
  obtain ⟨N,hN⟩ := eventually_atTop.mp htail
  let B := ∑ n ∈ range N, |(a n : ℝ)|
  have hB : 0 ≤ B := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨B,Real.log y,Real.log_pos hy1,(Real.log_lt_iff_lt_exp hy0).mpr hye,fun n => ?_⟩
  rw [Real.exp_add, mul_comm (Real.log y),Real.exp_natCast_mul,Real.exp_log hy0]
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (le_mul_of_one_le_left (by positivity) (Real.one_le_exp hB))
  · have h : |(a n : ℝ)| ≤ B := single_le_sum (f := fun k => |(a k : ℝ)|)
      (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))
    exact (h.trans (by linarith [Real.add_one_le_exp B] : B ≤ Real.exp B)).trans
      (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ hy1.le))


/-- A single slope/size coefficient for arbitrarily many fixed powers. Only the
minimum shift cutoff depends on the number of powers. -/
theorem transformed (ht : 0 < t) (ha : ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B+t*n))
    (hw : t < w) (r : ℕ) :
    ∃ D : ℕ, ∀ {d R : ℕ} (s j : Fin d → ℕ), D ≤ R → (∀ i, s i ≤ R) →
      (∀ i, j i < r) → ∀ v i, |(transform R (raw R (coeff a) s
        (fun i n => (n:ℤ)^(j i))) v i : ℝ)| ≤ Real.exp ((2+w)*R + w*v) := by
  choose A hA using growth ht ha hw
  obtain ⟨D,hD⟩ := exists_nat_gt (∑ j ∈ range r, |A j|)
  have hw' : 0 < w := ht.trans hw
  refine ⟨D,?_⟩
  intro d R s j hR hs hj v i
  have hsmall : A (j i) ≤ (R:ℝ) := by
    refine (le_abs_self _).trans ((single_le_sum (f:=fun k => |A k|)
      (fun k _ => abs_nonneg _) (mem_range.mpr (hj i))).trans ?_)
    exact hD.le.trans (by exact_mod_cast hR)
  have hbound (u n : ℕ) (hu : u ≤ R) (hn : n ≤ v) :
      |(bt (fun k => wt (initial a) (j i) (k+u)) n : ℝ)| ≤
        Real.exp ((2+w)*R + w*v) := by
    rw [← bt_shift]
    refine (col_diff_bound hw'.le (hA (j i)) u n).trans (Real.exp_le_exp.mpr ?_)
    have hu' : (u:ℝ) ≤ R := by exact_mod_cast hu
    have hn' : (n:ℝ) ≤ v := by exact_mod_cast hn
    nlinarith
  by_cases hv : v < R
  · rw [transform_head _ _ hv, raw]
    split_ifs with h
    · have hle := hs i
      simpa [bt, wt, initial, coeff] using hbound (v+s i-R) 0 (by omega) (Nat.zero_le _)
    · simpa using (Real.exp_pos ((2+w)*R+w*v)).le
  · have eq : transform R (raw R (coeff a) s (fun i n => (n:ℤ)^(j i))) v i =
        bt (fun k => wt (initial a) (j i) (k+s i)) (v-R) := by
      let V := raw R (coeff a) s (fun i n => (n:ℤ)^(j i))
      have h := transform_tail R V (v-R) i
      rw [Nat.add_sub_of_le (by omega : R ≤ v)] at h
      rw [h]
      apply sum_congr rfl
      intro k _
      simp [V,raw,wt,initial,coeff,Nat.add_assoc]
    rw [eq]
    exact hbound (s i) (v-R) (hs i) (Nat.sub_le v R)

#print axioms transformed
#print axioms growth
#print axioms envelope
#print axioms bt_power
end DirectionSeven.Power
