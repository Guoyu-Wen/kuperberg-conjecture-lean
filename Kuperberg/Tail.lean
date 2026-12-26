import Mathlib

/-!
The integer shift identity (C11) is an input. We use all integer indices, including
negative indices, when comparing the final nonzero terms modulo a prime.
-/

namespace DirectionSeven.Tail

open Finset Polynomial

def initial (a : ℕ → ℤ) (j : ℕ) : ℤ := (fwdDiff 1)^[j] a 0

theorem newton (a : ℕ → ℤ) (n : ℕ) :
    a n = ∑ j ∈ range (n + 1), (n.choose j : ℤ) * initial a j := by
  simpa [initial, nsmul_eq_mul] using shift_eq_sum_fwdDiff_iter (1 : ℕ) a n 0

/-- Only the period congruence for this one prime is needed. -/
theorem prime_tail {a : ℕ → ℤ} {p : ℕ} (hp : p.Prime)
    (hmod : ∀ n, (p : ℤ) ∣ a (n + p) - a n) :
    ∀ j, p ≤ j → (p : ℤ) ∣ initial a j := by
  have base (n : ℕ) : (((fwdDiff 1)^[p] a n : ℤ) : ZMod p) = 0 := by
    have e := shift_eq_sum_fwdDiff_iter (1 : ℕ) a p n
    rw [sum_range_succ] at e
    simp at e
    have ez := congrArg (fun z : ℤ => (z : ZMod p)) e
    simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast] at ez
    have hn := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hmod n)
    rw [Int.cast_sub, sub_eq_zero] at hn
    rw [hn, sum_eq_single_of_mem 0 (mem_range.mpr hp.pos)] at ez
    · simpa [eq_comm] using ez
    · intro k hk hk0
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_self hk0 (mem_range.mp hk)),
        zero_mul]
  have all (j : ℕ) (hj : p ≤ j) (n : ℕ) :
      (((fwdDiff 1)^[j] a n : ℤ) : ZMod p) = 0 := by
    induction j, hj using Nat.le_induction generalizing n with
    | base => exact base n
    | succ j hj ih =>
      rw [Function.iterate_succ_apply', fwdDiff, Int.cast_sub, ih, ih, sub_zero]
  exact fun j hj => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (all j hj 0)

/-- Extend only the original sequence by zero. Subsequent shifts are bilateral. -/
def weighted (b : ℕ → ℤ) (f : ℤ → ℤ) (n : ℤ) : ℤ :=
  f n * if 0 ≤ n then b n.toNat else 0

def act (G : ℤ[X]) (x : ℤ → ℤ) (n : ℤ) : ℤ :=
  ∑ i ∈ G.support, G.coeff i * x (n + i)

/-- Inputs after cancellation in (C11). The polynomial G represents Γ/p^A,
and W t represents the t-th polynomial after removing both p^A and E^s. -/
structure Certificate (b : ℕ → ℤ) (p D : ℕ) where
  r : ℕ
  s : ℕ
  G : ℤ[X]
  W : Fin r → ℤ[X]
  j : Fin r → ℕ
  F : ℤ → ℤ
  low : ∃ i < s, (G.coeff i : ZMod p) ≠ 0
  units : ∀ m : ℕ, D < m → m < p → (F m : ZMod p) ≠ 0
  identity : ∀ n : ℤ, act G (weighted b F) n =
    ∑ t : Fin r, act (W t) (weighted b (fun z => Ring.choose z (j t))) (n + s)

theorem last_le {b : ℕ → ℤ} {p D m : ℕ} (hp : p.Prime) (c : Certificate b p D)
    (hmp : m < p) (hm : (b m : ZMod p) ≠ 0)
    (ht : ∀ n : ℕ, m < n → (b n : ZMod p) = 0) : m ≤ D := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  by_contra! hD
  let i := Nat.find c.low
  have hi : i < c.s ∧ (c.G.coeff i : ZMod p) ≠ 0 := Nat.find_spec c.low
  have hmem : i ∈ c.G.support := by
    apply Polynomial.mem_support_iff.mpr
    intro h0
    exact hi.2 (by rw [h0, Int.cast_zero])
  have later (f : ℤ → ℤ) (n : ℤ) (hn : (m : ℤ) < n) :
      (weighted b f n : ZMod p) = 0 := by
    rw [weighted, ite_eq_left (by omega), Int.cast_mul, ht n.toNat (by omega), mul_zero]
  let z : ℤ := (m : ℤ) - i
  have left : (act c.G (weighted b c.F) z : ZMod p) ≠ 0 := by
    rw [act, Int.cast_sum, sum_eq_single_of_mem i hmem]
    · have he : z + (i : ℤ) = m := sub_add_cancel _ _
      rw [he, weighted, ite_eq_left (Int.natCast_nonneg m), Int.toNat_natCast,
        Int.cast_mul, Int.cast_mul]
      exact mul_ne_zero hi.2 (mul_ne_zero (c.units m hD hmp) hm)
    · intro k _ hki
      rw [Int.cast_mul]
      rcases lt_or_gt_of_ne hki with h | h
      · have hzero : (c.G.coeff k : ZMod p) = 0 := by
          by_contra hk
          exact Nat.find_min c.low h ⟨h.trans hi.1, hk⟩
        rw [hzero, zero_mul]
      · rw [later _ _ (by dsimp [z]; omega), mul_zero]
  apply left
  rw [c.identity, Int.cast_sum]
  apply sum_eq_zero
  intro t _
  rw [act, Int.cast_sum]
  apply sum_eq_zero
  intro k _
  rw [Int.cast_mul, later _ _ (by dsimp [z]; omega), mul_zero]

/-- Take the largest exceptional index in the finite range [0,p).
This argument also handles the identically zero reduction. -/
theorem certificate_tail {b : ℕ → ℤ} {p D : ℕ} (hp : p.Prime)
    (c : Certificate b p D) (hlarge : ∀ j, p ≤ j → (p : ℤ) ∣ b j) :
    ∀ j, D < j → (p : ℤ) ∣ b j := by
  classical
  intro j hj
  by_contra hj0
  let S := (range p).filter (fun k => (b k : ZMod p) ≠ 0)
  have mem (k : ℕ) (hk : (b k : ZMod p) ≠ 0) : k ∈ S := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_, hk⟩
    exact lt_of_not_ge fun h => hk ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hlarge k h))
  have hjS := mem j (fun h => hj0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))
  have hS : S.Nonempty := ⟨j, hjS⟩
  let m := S.max' hS
  have hm : m ∈ S := S.max'_mem hS
  obtain ⟨hmp, hm0⟩ := mem_filter.mp hm
  have ht (k : ℕ) (hk : m < k) : (b k : ZMod p) = 0 := by
    by_contra h
    exact (not_le_of_gt hk) (S.le_max' k (mem k h))
  exact (not_le_of_gt hj) ((S.le_max' _ hjS).trans (last_le hp c (mem_range.mp hmp) hm0 ht))

/-- D stays fixed, while the prime may depend on the requested lower bound. -/
theorem uniform_zero {P : Set ℕ} {b : ℕ → ℤ} {D : ℕ}
    (h : ∀ U : ℕ, ∃ p ∈ P, p.Prime ∧ U < p ∧ ∀ j, D < j → (p : ℤ) ∣ b j) :
    ∀ j, D < j → b j = 0 := by
  intro j hj
  obtain ⟨p, _, _, hgt, hp⟩ := h (b j).natAbs
  by_contra hn
  exact (not_le_of_gt hgt) (by simpa using Int.natAbs_le_of_dvd_ne_zero (hp j hj) hn)

noncomputable def interpolant (b : ℕ → ℤ) (D : ℕ) : ℚ[X] :=
  ∑ j ∈ range (D + 1),
    descPochhammer ℚ j * C (j.factorial : ℚ)⁻¹ * C (b j : ℚ)

theorem eval_interpolant {a b : ℕ → ℤ} {D : ℕ}
    (hn : ∀ n, a n = ∑ j ∈ range (n + 1), (n.choose j : ℤ) * b j)
    (ht : ∀ j, D < j → b j = 0) (n : ℕ) :
    (interpolant b D).eval (n : ℚ) = (a n : ℚ) := by
  have he : (∑ j ∈ range (D + 1), (n.choose j : ℤ) * b j) = a n := by
    rw [hn]
    rcases le_total D n with h | h
    · apply sum_subset (range_mono (by omega))
      intro k _ hk
      rw [ht k (by rw [mem_range] at hk; omega), mul_zero]
    · symm
      apply sum_subset (range_mono (by omega))
      intro k _ hk
      rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hk; omega), Nat.cast_zero, zero_mul]
  rw [interpolant, Polynomial.eval_finsetSum, ← he, Int.cast_sum]
  apply sum_congr rfl
  intro j _
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
    Int.cast_mul, Int.cast_natCast, Nat.cast_choose_eq_descPochhammer_div, div_eq_mul_inv]

/-- Endgame from the original congruences and arbitrarily large primes in
the same fixed set carrying (C11), the low coefficient and the unit bound. -/
theorem polynomial_of_certificates {a : ℕ → ℤ} {P : Set ℕ} {D : ℕ}
    (hmod : ∀ p ∈ P, p.Prime → ∀ n, (p : ℤ) ∣ a (n + p) - a n)
    (h : ∀ U : ℕ, ∃ p ∈ P, p.Prime ∧ U < p ∧ Nonempty (Certificate (initial a) p D)) :
    (∀ j, D < j → initial a j = 0) ∧
      ∃ f : ℚ[X], ∀ n : ℕ, f.eval (n : ℚ) = (a n : ℚ) := by
  have ht : ∀ j, D < j → initial a j = 0 := by
    apply uniform_zero (P := P)
    intro U
    obtain ⟨p, hpP, hp, hu, ⟨c⟩⟩ := h U
    exact ⟨p, hpP, hp, hu, certificate_tail hp c (prime_tail hp (hmod p hpP hp))⟩
  exact ⟨ht, interpolant (initial a) D, eval_interpolant (newton a) ht⟩

#print axioms prime_tail
#print axioms last_le
#print axioms certificate_tail
#print axioms uniform_zero
#print axioms eval_interpolant
#print axioms polynomial_of_certificates

end DirectionSeven.Tail
