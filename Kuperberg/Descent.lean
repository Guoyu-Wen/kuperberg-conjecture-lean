import Mathlib

/-!
The descent argument after reduction of the row identities modulo p.
The coefficient ring can in particular be the polynomial ring over ZMod p.
-/

namespace DirectionSeven.Descent

open Finset

variable {p r j K : ℕ}

/-- The second base-p digit of j is nonzero when p ≤ j < p². -/
theorem choose_nodvd (hp : p.Prime) (hj : p ≤ j) (hsq : j < p^2) :
    ¬ p ∣ j.choose p := by
  let : Fact p.Prime := ⟨hp⟩
  have he : j.choose p ≡ j / p [MOD p] := by
    simpa [Nat.div_self hp.pos] using
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := j) (k := p) (p := p))
  have hlt : j / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [← sq])
  intro hd
  apply Nat.not_dvd_of_pos_of_lt (Nat.div_pos hj hp.pos) hlt
  exact Nat.modEq_zero_iff_dvd.mp (he.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))

/-- No injectivity assumption on the row labels is needed for this count. -/
theorem bound_of_descent (hp : 0 < p) {J : Fin r → ℕ}
    (hdown : ∀ i, p ≤ J i → ∃ k, J k = J i - p) (i : Fin r) :
    J i < r*p := by
  by_contra! h
  have hall (a : ℕ) (ha : a ≤ r) : ∃ k, J k + a*p = J i := by
    induction a with
    | zero => exact ⟨i, by simp⟩
    | succ a ih =>
      obtain ⟨k, hk⟩ := ih (by omega)
      have hb := (Nat.mul_le_mul_right p ha).trans h
      rw [Nat.succ_mul] at hb ⊢
      obtain ⟨l, hl⟩ := hdown k (by omega)
      exact ⟨l, by omega⟩
  have hex (a : Fin (r+1)) : ∃ k, J k + a.val*p = J i := hall _ (by omega)
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro a b hab
    have ha := hf a
    have hb := hf b
    rw [hab] at ha
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right hp (by omega)
  have hc := Fintype.card_le_of_injective f hinj
  simp at hc

section Ring

variable {R : Type*} [CommRing R]
variable {J : Fin r → ℕ} {G : R} {T : ℕ → Fin r → R}

/-- F represents the normalized determinants after reduction. Replacing one
row by an earlier one strictly decreases the sum of the labels. -/
theorem earlier_zero {F : (Fin r → ℕ) → R} (hJ : ∀ i, J i ≤ K)
    (hmin : ∀ L, (∀ i, L i ≤ K) → F L ≠ 0 → (∑ i, J i) ≤ ∑ i, L i)
    {u : ℕ} {i : Fin r} (hu : u < J i) :
    F (Function.update J i u) = 0 := by
  by_contra hn
  have hle (k : Fin r) : Function.update J i u k ≤ J k := by
    by_cases hk : k = i
    · subst k
      simpa using hu.le
    · simp [Function.update_of_ne hk]
  have hs := hmin _ (fun k => (hle k).trans (hJ k)) hn
  apply hs.not_gt
  exact sum_lt_sum (fun k _ => hle k) ⟨i, mem_univ i, by simpa using hu⟩

/-- Under the triangular vanishing condition, only the top coefficient on
the left survives. -/
theorem top_only (hT : ∀ u i, u < J i → T u i = 0)
    (i : Fin r) (hdiag : T (J i) i = G) (A : ℕ → R) :
    G * (∑ u ∈ range (J i+1), A u * T u i) = A (J i) * G^2 := by
  rw [sum_range_succ, sum_eq_zero (fun u hu => by rw [hT u i (mem_range.mp hu), mul_zero]),
    zero_add, hdiag]
  ring

variable [IsDomain R]

/-- The finite-sum identity is the input from the transformed row relation.
For a missing predecessor every summand on its right vanishes. -/
theorem descent_step [CharP R p] (hp : p.Prime) (hG : G ≠ 0)
    (hT : ∀ u i, u < J i → T u i = 0)
    {i : Fin r} (hpi : p ≤ J i) (hsq : J i < p^2)
    (C : Fin r → ℕ → R)
    (hC : ∀ k, J i - p < J k → ∀ u ≤ J k + p, C k u = 0)
    (hid : ((J i).choose p : R) * G^2 =
      ∑ k, ∑ u ∈ range (J k+p+1), C k u * T u i) :
    ∃ k, J k = J i - p := by
  have hchoose : ((J i).choose p : R) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff R p]
    exact choose_nodvd hp hpi hsq
  by_contra! hmiss
  apply mul_ne_zero hchoose (pow_ne_zero 2 hG)
  rw [hid]
  apply sum_eq_zero
  intro k _
  apply sum_eq_zero
  intro u hu
  have hle := mem_range.mp hu
  have hne := hmiss k
  by_cases hk : J i - p < J k
  · rw [hC k hk u (by omega), zero_mul]
  · rw [hT u i (by omega), mul_zero]

/-- Combined bound from the unshortened identity. F(L) is the residue of the
determinant divided by the common prime power. The expansion and the dependence
of its coefficients on the replaced-row residues are explicit hypotheses. -/
theorem bound_from_expansion [CharP R p] (hp : p.Prime)
    {F : (Fin r → ℕ) → R} (hJ : ∀ i, J i ≤ K) (hK : K < p^2)
    (hG : F J ≠ 0)
    (hmin : ∀ L, (∀ i, L i ≤ K) → F L ≠ 0 → (∑ i, J i) ≤ ∑ i, L i)
    (hexp : ∀ i, p ≤ J i → ∃ (A : ℕ → R) (C : Fin r → ℕ → R),
      A (J i) = ((J i).choose p : R) ∧
      (∀ k, F (Function.update J k (J i - p)) = 0 → ∀ u ≤ J k+p, C k u = 0) ∧
      F J * (∑ u ∈ range (J i+1), A u * F (Function.update J i u)) =
        ∑ k, ∑ u ∈ range (J k+p+1), C k u * F (Function.update J i u)) :
    ∀ i, J i < r*p := by
  let T := fun u i => F (Function.update J i u)
  have hT : ∀ u i, u < J i → T u i = 0 := fun _ _ hu => earlier_zero hJ hmin hu
  apply bound_of_descent hp.pos
  intro i hpi
  obtain ⟨A, C, hA, hC, hid⟩ := hexp i hpi
  apply descent_step hp hG hT hpi ((hJ i).trans_lt hK) C
  · exact fun k hk => hC k (hT _ k hk)
  · have hdiag : T (J i) i = F J := by simp [T]
    rw [← hA, ← top_only hT i hdiag A]
    exact hid

end Ring

#print axioms choose_nodvd
#print axioms bound_of_descent
#print axioms earlier_zero
#print axioms top_only
#print axioms descent_step
#print axioms bound_from_expansion

end DirectionSeven.Descent
