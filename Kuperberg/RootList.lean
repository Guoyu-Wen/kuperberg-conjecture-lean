import Kuperberg.Blocks

/-!
Turn rational splitting in (14) into a list of r integer linear factors.
The list retains multiplicities. Its height bound is fixed before choosing p.
-/

namespace DirectionSeven.RootList
open Polynomial Finset

private theorem enumerate {S : Multiset ℚ} {r : ℕ} (hcard : S.card = r) :
    ∃ z : Fin r → ℚ, ∀ f : ℚ → ℚ, (S.map f).prod = ∏ i, f (z i) := by
  have hlen : S.toList.length = r := by simpa using hcard
  clear hcard
  subst r
  refine ⟨S.toList.get, fun f => ?_⟩
  rw [← Multiset.prod_map_toList, ← List.prod_ofFn]
  change (S.toList.map f).prod = (List.ofFn (f ∘ S.toList.get)).prod
  rw [← List.map_ofFn, List.ofFn_get]

theorem of_splits {r : ℕ} {H : ℤ[X]} (hne : H ≠ 0) (hd : H.natDegree = r)
    (hs : (H.map (Int.castRingHom ℚ)).Splits) :
    ∃ (U : Fin r → ℤ) (V : Fin r → ℕ) (D : ℕ),
      (∀ i, 0 < V i) ∧ (∀ i, V i ≤ D) ∧ (∀ i, |U i| ≤ (D : ℤ)) ∧
      ∃ c d : ℤ, c ≠ 0 ∧ ∀ n : ℤ,
        c * Blocks.linearProduct U V n = d * H.eval n := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hcard : (H.map (Int.castRingHom ℚ)).roots.card = r := by
    rw [← hs.natDegree_eq_card_roots, natDegree_map_eq_of_injective hinj, hd]
  obtain ⟨z, hz⟩ := enumerate hcard
  let U := fun i => (z i).num
  let V := fun i => (z i).den
  let D := 1 + ∑ i, ((U i).natAbs + V i)
  have hD (i : Fin r) : (U i).natAbs + V i ≤ D := by
    exact le_trans (single_le_sum (f := fun i => (U i).natAbs + V i)
      (fun _ _ => Nat.zero_le _) (mem_univ i)) (Nat.le_add_left _ _)
  refine ⟨U, V, D, fun i => (z i).den_pos, fun i => ?_, fun i => ?_,
    H.leadingCoeff, ∏ i, (V i : ℤ), leadingCoeff_ne_zero.mpr hne, fun n => ?_⟩
  · exact (Nat.le_add_left _ _).trans (hD i)
  · rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr ((Nat.le_add_right _ _).trans (hD i))
  · have h := hs.eval_eq_prod_roots (Int.castRingHom ℚ n)
    rw [eval_map_apply, leadingCoeff_map_of_injective hinj, hz] at h
    have hlin (i : Fin r) : (V i : ℚ) * n - U i = V i * ((n : ℚ) - z i) := by
      have hnum : (U i : ℚ) = z i * V i :=
        (div_eq_iff (by exact_mod_cast (z i).den_pos.ne' : (V i : ℚ) ≠ 0)).mp
          (Rat.num_div_den (z i))
      rw [hnum]
      ring
    apply hinj
    simp only [Blocks.linearProduct, map_prod, map_mul, map_sub, h, Int.coe_castRingHom,
      Int.cast_natCast, hlin, prod_mul_distrib]
    ring

#print axioms of_splits

end DirectionSeven.RootList
