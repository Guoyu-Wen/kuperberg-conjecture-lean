import Mathlib

/-!
The determinant argument for common denominators. Throughout the local
choices of columns the matrix G is fixed. No density hypothesis is used.
-/

namespace DirectionSeven.Denominator

open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {d L p : ℕ} {G : Matrix ι ι ℤ}

/-- The L columns may be chosen separately at each prime. -/
def Witness (G : Matrix ι ι ℤ) (d L p : ℕ) : Prop :=
  ∃ v : Fin L → ι → ℤ,
    LinearIndependent (ZMod p) (fun i => fun j => (v i j : ZMod p)) ∧
      ∀ i j, (d : ℤ) ∣ (G.mulVec (v i)) j

/-- Complete the reduced columns to a basis, lift the additional columns to
integers, and factor d from the corresponding L columns of the product. -/
theorem complete_columns (hp : p.Prime) (hv : Witness G d L p) :
    ∃ U : Matrix ι ι ℤ, ¬ (p : ℤ) ∣ U.det ∧ (d : ℤ)^L ∣ G.det * U.det := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hi, hdiv⟩ := hv
  let β := ↥(Module.Basis.sumExtendIndex hi)
  let _ : Fintype β := Fintype.ofFinite _
  let B : Module.Basis (Fin L ⊕ β) (ZMod p) (ι → ZMod p) := Module.Basis.sumExtend hi
  have hc : Fintype.card (Fin L ⊕ β) = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_pi]
  let e : (Fin L ⊕ β) ≃ ι := Fintype.equivOfCardEq hc
  let col : (Fin L ⊕ β) → ι → ℤ :=
    Sum.elim v (fun k j => ((B (.inr k) j).val : ℤ))
  let U : Matrix ι ι ℤ := Matrix.of (fun i j => col (e.symm j) i)
  have hcol (z : Fin L ⊕ β) (i : ι) : (col z i : ZMod p) = B z i := by
    cases z with
    | inl j =>
      simp [col, B, Module.Basis.sumExtend]
      rfl
    | inr j => simp [col]
  refine ⟨U, ?_, ?_⟩
  · let M := (Int.castRingHom (ZMod p)).mapMatrix U
    have he : M.col = B ∘ e.symm := by
      funext j i
      exact hcol (e.symm j) i
    have hli : LinearIndependent (ZMod p) M.col := by
      rw [he]
      exact B.linearIndependent.comp _ e.symm.injective
    have hn := ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_col_iff_isUnit.mp hli)).ne_zero
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    exact hn (((Int.castRingHom (ZMod p)).map_det U).symm.trans h)
  · let f : (Fin L ⊕ β) → ℤ := Sum.elim (fun _ => d) (fun _ => 1)
    have hprod : (∏ j : ι, f (e.symm j)) = (d : ℤ)^L := by
      rw [Equiv.prod_comp e.symm f, Fintype.prod_sum_type]
      simp [f]
    have hfac (i j : ι) : f (e.symm j) ∣ (G * U) i j := by
      change f (e.symm j) ∣ G.mulVec (col (e.symm j)) i
      cases e.symm j with
      | inl k => exact hdiv k i
      | inr k => exact one_dvd _
    choose b hb using hfac
    have he : G * U = Matrix.of (fun i j => f (e.symm j) * (Matrix.of b) i j) := by
      ext i j
      exact hb i j
    rw [← Matrix.det_mul, he, Matrix.det_mul_row, hprod]
    exact dvd_mul_right _ _

/-- Combine all prime powers after cancelling each auxiliary determinant. -/
theorem power_dvd_det (h : ∀ p : ℕ, p.Prime → p ∣ d → Witness G d L p) :
    (d : ℤ)^L ∣ G.det := by
  rw [← Nat.cast_pow, ← Int.dvd_natAbs, Int.natCast_dvd_natCast,
    Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_cases hk0 : k = 0
  · simp [hk0]
  have hd : p ∣ d := hp.dvd_of_dvd_pow ((dvd_pow_self p hk0).trans hk)
  obtain ⟨U, hn, hu⟩ := complete_columns hp (h p hp hd)
  have hcp : Nat.Coprime p U.det.natAbs := by
    rw [hp.coprime_iff_not_dvd, ← Int.natCast_dvd_natCast, Int.dvd_natAbs]
    exact hn
  rw [← Nat.cast_pow, ← Int.dvd_natAbs, Int.natAbs_mul, Int.natCast_dvd_natCast] at hu
  exact (hcp.pow_left k).dvd_of_dvd_mul_right (hk.trans hu)

/-- The exponential bound on the determinant is quadratic in L. Passing
to the common denominator costs only a linear exponent. -/
theorem log_bound (hd : 0 < d) (hL : 0 < L) (hne : G.det ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ d → Witness G d L p)
    {C : ℝ} (hsize : Real.log |(G.det : ℝ)| ≤ C * (L : ℝ)^2) :
    Real.log (d : ℝ) ≤ C * L := by
  have hb := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr (power_dvd_det h))
  have hb' : (d : ℝ)^L ≤ |(G.det : ℝ)| := by exact_mod_cast hb
  have hl := (Real.log_le_log (by positivity) hb').trans hsize
  rw [Real.log_pow] at hl
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (L : ℝ))).mp
  linarith

open Polynomial

variable {r N : ℕ} {J : Type}

/-- Each coordinate records one coefficient of one component of X^i U. -/
noncomputable def shifted (N L : ℕ) (U : Fin r → ℤ[X]) (i : Fin L)
    (z : Fin r × Fin N) : ℤ := (X^i.val * U z.1).coeff z.2.val

/-- If one component survives reduction, the first surviving coefficient
detects the first nonzero shift in any putative relation. -/
theorem shifts_independent (hp : p.Prime) (U : Fin r → ℤ[X])
    (hdeg : ∀ k, (U k).natDegree + L ≤ N)
    (hn : ∃ k t, ¬ (p : ℤ) ∣ (U k).coeff t) :
    LinearIndependent (ZMod p)
      (fun i : Fin L => fun z => (shifted N L U i z : ZMod p)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hn
  let t := Nat.find hk
  have ht : ¬ (p : ℤ) ∣ (U k).coeff t := Nat.find_spec hk
  have hsmall (l : ℕ) (hl : l < t) : (p : ℤ) ∣ (U k).coeff l :=
    not_not.mp (Nat.find_min hk hl)
  have htdeg : t ≤ (U k).natDegree := by
    by_contra! hlt
    exact ht (by rw [coeff_eq_zero_of_natDegree_lt hlt]; exact dvd_zero _)
  refine Fintype.linearIndependent_iff.mpr fun c he j => ?_
  by_contra hj
  let S := univ.filter (fun i => c i ≠ 0)
  have hS : S.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  let i := S.min' hS
  have hi : c i ≠ 0 := (mem_filter.mp (S.min'_mem hS)).2
  have hlt : t + i.val < N := by have := hdeg k; omega
  let z : Fin r × Fin N := (k, ⟨t + i.val, hlt⟩)
  have he' : ∑ l : Fin L, c l * (shifted N L U l z : ZMod p) = 0 := by
    simpa [Finset.sum_apply] using congrFun he z
  rw [sum_eq_single i] at he'
  · have hne : ((U k).coeff t : ZMod p) ≠ 0 :=
      mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ht
    apply mul_ne_zero hi hne
    simpa [z, shifted] using he'
  · intro l _ hli
    by_cases hc : c l = 0
    · rw [hc, zero_mul]
    have hil : i < l := lt_of_le_of_ne
      (S.min'_le _ (mem_filter.mpr ⟨mem_univ l, hc⟩)) (Ne.symm hli)
    apply mul_eq_zero_of_right
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (p : ℤ) ∣ (X^l.val * U k).coeff (t + i.val)
    rw [coeff_X_pow_mul']
    split
    · exact hsmall _ (by omega)
    · exact dvd_zero _
  · simp

/-- The definition uses all coefficients at once, across all rows. -/
def Clears (W : J → Fin r → ℚ[X]) (d : ℕ) : Prop :=
  ∀ j k t, ∃ z : ℤ, (z : ℚ) = d * (W j k).coeff t

theorem minimal_survives {W : J → Fin r → ℚ[X]} {U : J → Fin r → ℤ[X]}
    (hd : 0 < d) (hmin : ∀ e : ℕ, 0 < e → Clears W e → d ≤ e)
    (hU : ∀ j k t, ((U j k).coeff t : ℚ) = d * (W j k).coeff t)
    (hp : p.Prime) (hpD : p ∣ d) :
    ∃ j k t, ¬ (p : ℤ) ∣ (U j k).coeff t := by
  by_contra! bad
  obtain ⟨e, he⟩ := hpD
  have he0 : 0 < e := Nat.pos_of_ne_zero (fun hx => by simp [hx] at he; omega)
  have hcl : Clears W e := by
    intro j k t
    obtain ⟨z, hz⟩ := bad j k t
    refine ⟨z, ?_⟩
    have h := hU j k t
    rw [he, hz, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_assoc] at h
    exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℚ) ≠ 0) h
  have he' := hmin e he0 hcl
  exact (not_lt_of_ge he') (by rw [he]; exact lt_mul_of_one_lt_left he0 hp.one_lt)

/-- An input identity for the shifted columns, together with minimality of
the denominator and room for shifts, supplies the local witnesses. -/
theorem polynomial_witness {W : J → Fin r → ℚ[X]} {U : J → Fin r → ℤ[X]}
    {A : Matrix (Fin r × Fin N) (Fin r × Fin N) ℤ}
    (hd : 0 < d) (hmin : ∀ e : ℕ, 0 < e → Clears W e → d ≤ e)
    (hU : ∀ j k t, ((U j k).coeff t : ℚ) = d * (W j k).coeff t)
    (hdeg : ∀ j k, (U j k).natDegree + L ≤ N)
    (hcol : ∀ j i z, (d : ℤ) ∣ A.mulVec (shifted N L (U j) i) z)
    (hp : p.Prime) (hpD : p ∣ d) : Witness A d L p := by
  obtain ⟨j, hj⟩ := minimal_survives hd hmin hU hp hpD
  exact ⟨shifted N L (U j), shifts_independent hp _ (hdeg j) hj, hcol j⟩

/-- In particular, the matrix A must be chosen before the prime. -/
theorem polynomial_denominator {W : J → Fin r → ℚ[X]} {U : J → Fin r → ℤ[X]}
    {A : Matrix (Fin r × Fin N) (Fin r × Fin N) ℤ}
    (hd : 0 < d) (hmin : ∀ e : ℕ, 0 < e → Clears W e → d ≤ e)
    (hU : ∀ j k t, ((U j k).coeff t : ℚ) = d * (W j k).coeff t)
    (hdeg : ∀ j k, (U j k).natDegree + L ≤ N)
    (hcol : ∀ j i z, (d : ℤ) ∣ A.mulVec (shifted N L (U j) i) z)
    (hL : 0 < L) (hne : A.det ≠ 0)
    {C : ℝ} (hsize : Real.log |(A.det : ℝ)| ≤ C * (L : ℝ)^2) :
    (d : ℤ)^L ∣ A.det ∧ Real.log (d : ℝ) ≤ C * L := by
  have h : ∀ p : ℕ, p.Prime → p ∣ d → Witness A d L p :=
    fun _ hp hpd => polynomial_witness hd hmin hU hdeg hcol hp hpd
  exact ⟨power_dvd_det h, log_bound hd hL hne h hsize⟩

#print axioms complete_columns
#print axioms power_dvd_det
#print axioms log_bound
#print axioms shifts_independent
#print axioms minimal_survives
#print axioms polynomial_witness
#print axioms polynomial_denominator

end DirectionSeven.Denominator
