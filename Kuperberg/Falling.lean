import Mathlib

/-!
The formal product and its degree bookkeeping below adapt the project file
ruzsa-elementary-phase2/lean/B.lean (first_layer, lowest, degree_dvd,
multiplier_bound). Here ONE falling factorial works at every prime at once.
Only the integral coefficient identities from division are inputs.
-/
open Polynomial
noncomputable section
namespace DirectionSeven.Falling

variable {K : Type*}

/-- Coefficient of the nth shift in the formal product A R. -/
def layer [CommRing K] (A R : ℕ → K[X]) (n : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (n+1), (A i).comp (X - C (↑(n-i) : K)) * R (n-i)

variable [Field K]

theorem first_layer (A R : ℕ → K[X]) (m : ℕ)
    (hA : ∀ i < m, A i = 0) : layer A R m = A m * R 0 := by
  unfold layer
  rw [Finset.sum_range_succ]
  have hz : ∀ i ∈ Finset.range m, (A i).comp (X - C (↑(m-i) : K)) * R (m-i) = 0 := by
    intro i hi
    simp [hA i (Finset.mem_range.mp hi)]
  rw [Finset.sum_eq_zero hz]
  simp

theorem lowest (A R : ℕ → K[X]) (S P : K[X]) (hS : S ≠ 0) (hP : P ≠ 0)
    (hH : R 0 ≠ 0)
    (hid : ∀ n, C (S.coeff n) * P = layer A R n) :
    ∃ m, A m ≠ 0 ∧ S.coeff m ≠ 0 ∧ C (S.coeff m) * P = A m * R 0 := by
  classical
  have hA : ∃ i, A i ≠ 0 := by
    by_contra! hz
    have ht := hid S.natDegree
    rw [first_layer A R _ (fun i _ ↦ hz i), hz, zero_mul, coeff_natDegree] at ht
    exact (mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hS)) hP) ht
  let m := Nat.find hA
  have hm : A m ≠ 0 := Nat.find_spec hA
  have hmin : ∀ i < m, A i = 0 := by
    intro i hi
    exact not_not.mp (Nat.find_min hA hi)
  have he := (hid m).trans (first_layer A R m hmin)
  refine ⟨m, hm, ?_, he⟩
  intro hz
  rw [hz, C_0, zero_mul] at he
  exact (mul_ne_zero hm hH) he.symm

theorem degree_dvd (A R : ℕ → K[X]) (S P : K[X]) (r : ℕ)
    (hS : S ≠ 0) (hP : P ≠ 0) (hH : R 0 ≠ 0)
    (hdH : (R 0).natDegree ≤ r)
    (hdA : ∀ i, (A i).natDegree + r ≤ P.natDegree)
    (hid : ∀ n, C (S.coeff n) * P = layer A R n) :
    (R 0).natDegree = r ∧ R 0 ∣ P := by
  obtain ⟨m, hm, hc, he⟩ := lowest A R S P hS hP hH hid
  constructor
  · have h := congrArg natDegree he
    rw [natDegree_C_mul hc, natDegree_mul hm hH] at h
    have := hdA m
    omega
  · refine ⟨C ((S.coeff m)⁻¹) * A m, ?_⟩
    calc
      P = C ((S.coeff m)⁻¹) * (C (S.coeff m) * P) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      _ = R 0 * (C ((S.coeff m)⁻¹) * A m) := by rw [he]; ring



/-- In a division step with current N-degree D, the extra multiplier is
    B(E) N^(D-r). Once D < r, take B = 0. No lower terms are needed. -/
theorem multiplier_bound (L M r : ℕ) (Q : ℤ[X]) (A : ℕ → ℕ → ℤ[X])
    (hM : r ≤ M)
    (h0 : ∀ i, A 0 i = 0)
    (hstep : ∀ t < L, ∃ (D : ℕ) (B : ℤ[X]), D ≤ M ∧ ∀ i,
      A (t+1) i = (∑ j ∈ Finset.range (i+1), C (Q.coeff j) * A t (i-j)) +
        C (B.coeff i) * X ^ (D-r)) :
    ∀ i, (A L i).natDegree + r ≤ M := by
  have hb : ∀ t ≤ L, ∀ i, (A t i).natDegree ≤ M-r := by
    intro t
    induction t with
    | zero => intro _ i; simp [h0]
    | succ t ih =>
      intro ht i
      obtain ⟨D, B, hD, he⟩ := hstep t ht
      rw [he i]
      apply natDegree_add_le_of_degree_le
      · apply natDegree_sum_le_of_forall_le
        intro j _
        exact (natDegree_C_mul_le _ _).trans (ih (by omega) (i-j))
      · exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le_sub_right hD r)
  intro i
  have := hb L le_rfl i
  omega



def fall (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  ∏ i ∈ Finset.range n, (X - C (i : R))

theorem fall_degree (n : ℕ) : (fall K n).natDegree = n := by
  unfold fall
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

theorem fall_splits (n : ℕ) : (fall K n).Splits :=
  Splits.prod fun _ _ => Splits.X_sub_C _

variable {p : ℕ} [Fact p.Prime]

theorem cancel (n d : ℕ) (hd : d ≠ 0)
    (hv : d.factorization p < n.factorial.factorization p)
    (v w : ℤ) (hc : (d : ℤ) * v = n.factorial * w) :
    (v : ZMod p) = 0 := by
  have hp : p.Prime := Fact.out
  let k := n.factorial.factorization p
  have h : p ^ k ∣ n.factorial := (hp.pow_dvd_iff_le_factorization
    (Nat.factorial_ne_zero n)).mpr le_rfl
  have hdiv : (p : ℤ) ^ k ∣ (d : ℤ) * v := by
    rw [hc]
    exact dvd_mul_of_dvd_left (by exact_mod_cast h) _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_contra hh
  have ht := (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right k hh hdiv
  exact hv.not_ge ((hp.pow_dvd_iff_le_factorization hd).mp (by exact_mod_cast ht))

theorem split_from_falling (r n d : ℕ) (A : ℕ → ℕ → ℤ[X]) (R V U : ℕ → ℤ[X]) (Q : ℤ[X])
    (hd : d ≠ 0) (hv : d.factorization p < n.factorial.factorization p)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hH : (R 0).map (Int.castRingHom (ZMod p)) ≠ 0)
    (hq : Q.coeff 0 = (R 0).coeff r) (hdH : (R 0).natDegree ≤ r) (hn : r ≤ n)
    (h0 : ∀ i, A 0 i = 0)
    (hstep : ∀ t < n, ∃ (D : ℕ) (B : ℤ[X]), D ≤ n ∧ ∀ i,
      A (t+1) i = (∑ j ∈ Finset.range (i+1), C (Q.coeff j) * A t (i-j)) +
        C (B.coeff i) * X ^ (D-r))
    (hc : ∀ i j, (d : ℤ) * (V i).coeff j = n.factorial * (U i).coeff j)
    (hid : ∀ i, C ((Q ^ n).coeff i) * fall ℤ n = layer (A n) R i + V i) :
    (R 0).natDegree = r ∧ Q.eval 0 ≠ 0 ∧
    ((R 0).map (Int.castRingHom (ZMod p))).natDegree = r ∧
    (R 0).map (Int.castRingHom (ZMod p)) ∣ fall (ZMod p) n ∧
    ((R 0).map (Int.castRingHom (ZMod p))).Splits := by
  have hdA := multiplier_bound n n r Q A hn h0 hstep
  let f := Int.castRingHom (ZMod p)
  have hV : ∀ i, (V i).map f = 0 := by
    intro i
    ext j
    rw [coeff_map, coeff_zero]
    exact cancel n d hd hv _ _ (hc i j)
  have hprod : ∀ i, C (((Q ^ n).map f).coeff i) * fall (ZMod p) n =
      layer (fun j => (A n j).map f) (fun j => (R j).map f) i := by
    intro i
    have ht := congrArg (Polynomial.map f) (hid i)
    rw [Polynomial.map_mul, map_C, Polynomial.map_add, hV i, add_zero] at ht
    rw [coeff_map]
    simpa only [fall, Polynomial.map_prod, layer, Polynomial.map_sum, Polynomial.map_mul,
      map_comp, Polynomial.map_sub, map_X, Polynomial.map_natCast, map_C, map_natCast] using ht
  have hS : (Q ^ n).map f ≠ 0 := by rw [Polynomial.map_pow]; exact pow_ne_zero _ hQ
  have hP : fall (ZMod p) n ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
  have hdeg : ∀ i, ((A n i).map f).natDegree + r ≤ (fall (ZMod p) n).natDegree := by
    intro i
    rw [fall_degree]
    exact (Nat.add_le_add_right natDegree_map_le r).trans (hdA i)
  have hle : ((R 0).map f).natDegree ≤ (R 0).natDegree := natDegree_map_le
  obtain ⟨hfull, hdiv⟩ := degree_dvd (fun i => (A n i).map f) (fun i => (R i).map f)
    _ _ r hS hP hH (hle.trans hdH) hdeg hprod
  have hreal : (R 0).natDegree = r := le_antisymm hdH (hfull ▸ hle)
  refine ⟨hreal, ?_, hfull, hdiv, (fall_splits n).of_dvd hP hdiv⟩
  have hnz : R 0 ≠ 0 := fun hz => hH (by rw [hz, Polynomial.map_zero])
  rw [← coeff_zero_eq_eval_zero, hq, ← hreal, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hnz

#print axioms multiplier_bound
#print axioms degree_dvd
#print axioms cancel
#print axioms split_from_falling
end DirectionSeven.Falling
