import Kuperberg.Selection

/-! Passing between real and integer cutoffs preserves the lower density. -/
namespace DirectionSeven.RealCutoff
open Filter Selection

theorem liminf_eq (P : Set ℕ) :
    liminf (fun x : ℝ => theta P ⌊x⌋₊ / x) atTop =
      liminf (fun n : ℕ => theta P n / n) atTop := by
  have pos (n : ℕ) : 0 ≤ theta P n := Finset.sum_nonneg fun _ h => logpos h
  have hn : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => theta P n / n) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n =>
      div_nonneg (pos n) (Nat.cast_nonneg n))
  have hx : IsBoundedUnder (· ≥ ·) atTop (fun x : ℝ => theta P ⌊x⌋₊ / x) :=
    isBoundedUnder_of_eventually_ge ((eventually_ge_atTop (0 : ℝ)).mono fun _ h =>
      div_nonneg (pos _) h)
  have un : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ => theta P n / n) := by
    apply isCoboundedUnder_ge_of_eventually_le _ (x := Real.log 4)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n h
    rw [div_le_iff₀ (by exact_mod_cast h : 0 < (n : ℝ)), mul_comm]
    exact upper P n
  have ux : IsCoboundedUnder (· ≥ ·) atTop (fun x : ℝ => theta P ⌊x⌋₊ / x) := by
    apply isCoboundedUnder_ge_of_eventually_le _ (x := Real.log 4)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x h
    rw [div_le_iff₀ h, mul_comm]
    exact (upper P _).trans (mul_le_mul_of_nonneg_right (Nat.floor_le h.le)
      (Real.log_nonneg (by norm_num)))
  apply le_antisymm
  · apply (le_liminf_iff un hn).mpr
    intro y hy
    have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa only [Nat.floor_natCast] using ht.eventually (eventually_lt_of_lt_liminf hy hx)
  · apply (le_liminf_iff ux hx).mpr
    intro y hy
    obtain ⟨z,hyz,hz⟩ := exists_between hy
    have ht : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
    have hratio : Tendsto (fun x : ℝ => z * (↑⌊x⌋₊ / x)) atTop (nhds z) := by
      simpa only [mul_one] using (tendsto_nat_floor_div_atTop (R := ℝ)).const_mul z
    filter_upwards [ht.eventually (eventually_lt_of_lt_liminf hz hn),
      hratio.eventually (lt_mem_nhds hyz), ht.eventually (eventually_gt_atTop (0 : ℕ)),
      eventually_gt_atTop (0 : ℝ)] with x h h' hfloor hx'
    have hpos : 0 < (⌊x⌋₊ : ℝ) := by exact_mod_cast hfloor
    apply lt_trans h'
    rw [← div_mul_div_cancel₀ hpos.ne' (a := theta P ⌊x⌋₊) (c := x)]
    exact mul_lt_mul_of_pos_right h (div_pos hpos hx')

#print axioms liminf_eq

end DirectionSeven.RealCutoff
