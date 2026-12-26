import Kuperberg.Descent

/-!
The minimum order of the minors is the least a for which some minor is
not divisible by p^(a+1). Zero minors therefore need no special valuation.
At a plateau the same power clears every replacement up to K+p.
-/
namespace DirectionSeven.Minors
open Polynomial Finset
open scoped Classical
noncomputable section

variable {r p m L B K : ℕ} {U : ℕ → Fin r → ℤ[X]}

def det (U : ℕ → Fin r → ℤ[X]) (J : Fin r → ℕ) : ℤ[X] :=
  (Matrix.of fun i => U (J i)).det

def extend (V : Fin (L+1) → Fin r → ℤ[X]) (u : ℕ) : Fin r → ℤ[X] :=
  if h : u ≤ L then V ⟨u, Nat.lt_succ_of_le h⟩ else 0

theorem extend_le (V : Fin (L+1) → Fin r → ℤ[X]) {u : ℕ} (h : u ≤ L) :
    extend V u = V ⟨u, Nat.lt_succ_of_le h⟩ := dite_eq_left h

@[simp] theorem extend_val (V : Fin (L+1) → Fin r → ℤ[X]) (j : Fin (L+1)) :
    extend V j.val = V j := extend_le V (Nat.le_of_lt_succ j.isLt)

/-- Multiply each diagonal entry by its factorial before evaluating at
zero. This avoids dividing by any factorial modulo p. -/
theorem initial {V : Fin (L+1) → Fin r → ℤ[X]} {d : ℕ} {Q : ℤ[X]}
    (hp : p.Prime) (hr : r ≤ L) (hd : 0 < d) (hQ : ¬ (p : ℤ) ∣ Q.eval 0)
    (upper : ∀ j k, j.val < k.val → V j k = 0)
    (diagonal : ∀ j k, j.val = k.val →
      C (j.val.factorial : ℤ) * V j k = C (d : ℤ) * Q^L) :
    ¬ C ((p : ℤ)^(r * d.factorization p + 1)) ∣ det (extend V) Fin.val := by
  let A : Matrix (Fin r) (Fin r) ℤ[X] := Matrix.of fun i => extend V i.val
  have hA : A.IsLowerTriangular := by
    intro i j h
    change extend V i.val j = 0
    rw [extend_le V (i.isLt.le.trans hr)]
    exact upper _ _ h
  have hprod : (∏ i : Fin r, C (i.val.factorial : ℤ)) * det (extend V) Fin.val =
      (C (d : ℤ) * Q^L)^r := by
    change _ * A.det = _
    rw [Matrix.det_of_isLowerTriangular A hA, ← prod_mul_distrib]
    calc
      _ = ∏ _ : Fin r, (C (d : ℤ) * Q^L) := by
        apply prod_congr rfl
        intro i _
        change _ * extend V i.val i = _
        rw [extend_le V (i.isLt.le.trans hr)]
        exact diagonal _ _ rfl
      _ = _ := by simp
  intro hh
  have hdiv : C ((p : ℤ)^(r * d.factorization p + 1)) ∣ (C (d : ℤ) * Q^L)^r :=
    hprod ▸ dvd_mul_of_dvd_right hh (∏ i : Fin r, C (i.val.factorial : ℤ))
  obtain ⟨B, hB⟩ := hdiv
  have he := congrArg (eval (0 : ℤ)) hB
  simp only [eval_pow, eval_mul, eval_C, mul_pow] at he
  have hp' := Nat.prime_iff_prime_int.mp hp
  have hnd : ¬ (p : ℤ) ∣ (Q.eval 0 ^ L)^r :=
    fun h => hQ (hp'.dvd_of_dvd_pow (hp'.dvd_of_dvd_pow h))
  have hu : (p : ℤ)^(r * d.factorization p + 1) ∣ (d : ℤ)^r :=
    hp'.pow_dvd_of_dvd_mul_right _ hnd ⟨_, he⟩
  have hle := (hp.pow_dvd_iff_le_factorization (pow_ne_zero r hd.ne')).mp
    (by exact_mod_cast hu : p^(r * d.factorization p + 1) ∣ d^r)
  simp [Nat.factorization_pow] at hle

structure Chosen (p K : ℕ) (U : ℕ → Fin r → ℤ[X]) where
  J : Fin r → ℕ
  bound : ∀ i, J i ≤ K
  a : ℕ
  normalized : (Fin r → ℕ) → ℤ[X]
  eqn : ∀ I, (∀ i, I i ≤ K+p) → det U I = C ((p : ℤ)^a) * normalized I
  nonzero : (normalized J).map (Int.castRingHom (ZMod p)) ≠ 0
  minimal : ∀ I, (∀ i, I i ≤ K) → (normalized I).map (Int.castRingHom (ZMod p)) ≠ 0 →
    (∑ i, J i) ≤ ∑ i, I i

namespace Chosen
variable (h : Chosen p K U)

def G : ℤ[X] := h.normalized h.J
def T (u : ℕ) (i : Fin r) : ℤ[X] := h.normalized (Function.update h.J i u)
def F (I : Fin r → ℕ) : (ZMod p)[X] := (h.normalized I).map (Int.castRingHom (ZMod p))

theorem eqn_G : det U h.J = C ((p : ℤ)^h.a) * h.G :=
  h.eqn h.J (fun i => (h.bound i).trans (Nat.le_add_right _ _))

theorem eqn_T {u : ℕ} (hu : u ≤ K+p) (i : Fin r) :
    det U (Function.update h.J i u) = C ((p : ℤ)^h.a) * h.T u i := by
  apply h.eqn
  intro j
  by_cases he : j = i
  · simpa [he] using hu
  · rw [Function.update_of_ne he]
    exact (h.bound j).trans (Nat.le_add_right _ _)

theorem diag (i : Fin r) : h.T (h.J i) i = h.G := by simp [T, G]

theorem earlier_zero {u : ℕ} {i : Fin r} (hu : u < h.J i) :
    (h.T u i).map (Int.castRingHom (ZMod p)) = 0 :=
  Descent.earlier_zero (F := h.F) h.bound h.minimal hu

end Chosen

theorem C_dvd_iff_reduction_zero (p : ℕ) (W : ℤ[X]) :
    C (p : ℤ) ∣ W ↔ W.map (Int.castRingHom (ZMod p)) = 0 := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro h
    ext i
    rw [coeff_map, coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i)
  · intro h i
    have he := congrArg (fun f : (ZMod p)[X] => f.coeff i) h
    simp only [coeff_map, coeff_zero] at he
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he

/-- An upper bound on the order of the initial minor gives exactly the
three inputs needed for the plateau argument in Join. -/
theorem select (U : ℕ → Fin r → ℤ[X]) (hr : r ≤ m)
    (hinit : ¬ C ((p : ℤ)^(B+1)) ∣ det U Fin.val) :
    ∃ μ : ℕ → ℕ, μ m ≤ B ∧
      (∀ t, m ≤ t → t+p ≤ L → μ (t+p) ≤ μ t) ∧
      ∀ K, m ≤ K → K+p ≤ L → μ K = μ (K+p) → Nonempty (Chosen p K U) := by
  let bad (t a : ℕ) := ∃ I : Fin r → ℕ, (∀ i, I i ≤ max m t) ∧
    ¬ C ((p : ℤ)^(a+1)) ∣ det U I
  have start (t : ℕ) : bad t B :=
    ⟨Fin.val, fun i => i.isLt.le.trans (hr.trans (le_max_left _ _)), hinit⟩
  have ex (t : ℕ) : ∃ a, bad t a := ⟨B, start t⟩
  let μ := fun t => Nat.find (ex t)
  refine ⟨μ, Nat.find_min' (ex m) (start m), ?_, ?_⟩
  · intro t _ _
    obtain ⟨I, hI, hfail⟩ := Nat.find_spec (ex t)
    exact Nat.find_min' (ex (t+p)) ⟨I, fun i =>
      (hI i).trans (max_le_max_left m (Nat.le_add_right t p)), hfail⟩
  intro K hK _ heq
  have common (I : Fin r → ℕ) (hI : ∀ i, I i ≤ K+p) :
      C ((p : ℤ)^(μ K)) ∣ det U I := by
    rw [heq]
    by_cases hzero : μ (K+p) = 0
    · simp [hzero]
    by_contra hn
    apply Nat.find_min (ex (K+p)) (Nat.sub_lt (Nat.pos_of_ne_zero hzero) (by decide : 0 < 1))
    refine ⟨I, fun i => (hI i).trans (le_max_right _ _), ?_⟩
    rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hzero)]
  have factor (I : Fin r → ℕ) : ∃ W : ℤ[X],
      (∀ i, I i ≤ K+p) → det U I = C ((p : ℤ)^(μ K)) * W := by
    by_cases hI : ∀ i, I i ≤ K+p
    · obtain ⟨W, hw⟩ := common I hI
      exact ⟨W, fun _ => hw⟩
    · exact ⟨0, fun h => (hI h).elim⟩
  choose F hF using factor
  have attains : ∃ s : ℕ, ∃ I : Fin r → ℕ, (∀ i, I i ≤ K) ∧
      (F I).map (Int.castRingHom (ZMod p)) ≠ 0 ∧ (∑ i, I i) = s := by
    obtain ⟨I, hi, hn⟩ := Nat.find_spec (ex K)
    rw [max_eq_right hK] at hi
    refine ⟨_, I, hi, ?_, rfl⟩
    intro hz
    apply hn
    rw [hF I (fun i => (hi i).trans (Nat.le_add_right _ _)), pow_succ, map_mul]
    exact mul_dvd_mul_left _ ((C_dvd_iff_reduction_zero p _).mpr hz)
  obtain ⟨J, hJ, hne, hsum⟩ := Nat.find_spec attains
  refine ⟨⟨J, hJ, μ K, F, hF, hne, ?_⟩⟩
  intro I hI hn
  rw [hsum]
  exact Nat.find_min' attains ⟨I, hI, hn, rfl⟩

#print axioms initial
#print axioms Chosen.eqn_G
#print axioms Chosen.eqn_T
#print axioms Chosen.diag
#print axioms Chosen.earlier_zero
#print axioms select
end
end DirectionSeven.Minors
