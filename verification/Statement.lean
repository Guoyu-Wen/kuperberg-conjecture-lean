import Kuperberg

open Filter Polynomial
open scoped Classical ENNReal

/-- The public statement with both weighted prime count and finite difference expanded. -/
theorem audited_statement
    (P : Set ℕ) (a : ℕ → ℤ) (β : ℝ)
    (hβ : β = liminf (fun x : ℝ =>
      (∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p ∈ P),
        Real.log (p : ℝ)) / x) atTop)
    (hpositive : 0 < β)
    (hcongr : ∀ p ∈ P, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ a (n + p) - a n)
    (hgrowth : limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1/(n : ℝ))) atTop <
      ENNReal.ofReal (Real.exp β)) :
    (∃ D : ℕ, ∀ U : ℕ, ∃ p ∈ P, p.Prime ∧ U < p ∧
      ∀ j : ℕ, D < j → (p : ℤ) ∣
        ((fun (u : ℕ → ℤ) (n : ℕ) => u (n + 1) - u n)^[j] a) 0) ∧
    (∃ f : ℚ[X], ∀ n : ℕ, f.eval (n : ℚ) = (a n : ℚ)) := by
  have hθ : β = liminf (fun x : ℝ => DirectionSeven.Selection.theta P ⌊x⌋₊ / x) atTop := by
    simpa only [DirectionSeven.Selection.theta, DirectionSeven.Selection.primes] using hβ
  have hΔ : (fwdDiff (1 : ℕ) : (ℕ → ℤ) → ℕ → ℤ) =
      (fun (u : ℕ → ℤ) (n : ℕ) => u (n + 1) - u n) := rfl
  simpa only [DirectionSeven.Tail.initial, hΔ] using
    DirectionSeven.real_cutoff P a β hθ hpositive (fun p hprime hmem => hcongr p hmem hprime) hgrowth

#print axioms audited_statement


#print axioms DirectionSeven.truncation
#print axioms DirectionSeven.positive_liminf
#print axioms DirectionSeven.real_cutoff
