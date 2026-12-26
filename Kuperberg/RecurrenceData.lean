import Kuperberg.Tail

/-! A scalar relation in normal order, with the shift on the left. -/

namespace DirectionSeven.Recurrence
open Polynomial

structure Data (b : ℕ → ℤ) (r M : ℕ) where
  Q : ℤ[X]
  R : ℕ → ℤ[X]
  hr : 0 < r
  hQ : Q ≠ 0
  hH : R 0 ≠ 0
  top : ∀ i, Q.coeff i = (R i).coeff r
  deg : ∀ i, (R i).natDegree ≤ r
  supp : ∀ i, M < i → R i = 0
  rel : ∀ n : ℤ, ∑ i ∈ Finset.range (M+1),
    Tail.weighted b (fun z => (R i).eval z) (n+i) = 0

theorem Data.degQ {b : ℕ → ℤ} {r M : ℕ} (c : Data b r M) :
    c.Q.natDegree ≤ M := by
  by_contra! h
  apply leadingCoeff_ne_zero.mpr c.hQ
  rw [← coeff_natDegree, c.top, c.supp _ h, coeff_zero]

#print axioms Data.degQ
end DirectionSeven.Recurrence
