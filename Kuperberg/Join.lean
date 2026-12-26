import Kuperberg.Selection
import Kuperberg.Blocks
import Kuperberg.Tail
import Kuperberg.Falling
import Kuperberg.Grid

/-!
Section 6 to the conclusion. This conditional theorem isolates the two algebraic
inputs at a plateau (the normalized determinant factorization and the shift
identity). It does not assume the existence of suitable primes or a tail bound.
-/

namespace DirectionSeven.Join
open Polynomial Filter Tail

theorem plateau {r k ν L p : ℕ} {μ : ℕ → ℕ}
    (hcap : (ν + 1)*p*(r*k + r + 1) ≤ L)
    (hmax : μ (r*k*p) ≤ r*ν)
    (hstep : ∀ t, r*k*p ≤ t → t + p ≤ L → μ (t+p) ≤ μ t) :
    ∃ K, r*k*p ≤ K ∧ K+p ≤ L ∧ μ K = μ (K+p) := by
  have h : r*k*p + (r*ν+1)*p ≤ L := by
    apply le_trans _ hcap
    nlinarith [Nat.zero_le (ν*p*r*k)]
  by_contra none
  have fall (i : ℕ) (hi : i ≤ r*ν + 1) :
      μ (r*k*p + i*p) + i ≤ r*ν := by
    induction i with
    | zero => simpa
    | succ i ih =>
      have hmul := Nat.mul_le_mul_right p hi
      rw [Nat.succ_mul] at hmul ⊢
      have hc : r*k*p + i*p + p ≤ L := by omega
      have hle := hstep (r*k*p+i*p) (by omega) hc
      have hne : μ (r*k*p+i*p) ≠ μ (r*k*p+i*p+p) :=
        fun e => none ⟨_,by omega,hc,e⟩
      rw [← Nat.add_assoc (r*k*p) (i*p) p]
      have := ih (by omega)
      omega
  have := fall (r*ν+1) le_rfl
  omega

/-- Multiplying by a polynomial with unit constant term does not delay the first
nonzero coefficient. H includes the scalar and the power of the original Q. -/
theorem low {p s : ℕ} (hp : p.Prime) {G : ℤ[X]} {H R : (ZMod p)[X]}
    (hG : G.map (Int.castRingHom (ZMod p)) = H*R)
    (hH : H.coeff 0 ≠ 0) (hR : R ≠ 0) (hd : R.natDegree < s) :
    ∃ i < s, (G.coeff i : ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : H ≠ 0 := fun h => hH (by rw [h, coeff_zero])
  refine ⟨(H*R).natTrailingDegree, ?_, ?_⟩
  · rw [natTrailingDegree_mul hn hR, natTrailingDegree_eq_zero.mpr (.inr hH), zero_add]
    exact R.natTrailingDegree_le_natDegree.trans_lt hd
  · have h := coeff_natTrailingDegree_ne_zero.mpr (mul_ne_zero hn hR)
    rw [← hG, coeff_map, hG] at h
    exact h

theorem shift_act (s : ℕ) (W : ℤ[X]) (x : ℤ → ℤ) (n : ℤ) :
    act (X^s * W) x n = act W x (n + s) := by
  rw [mul_comm]
  unfold act
  symm
  apply Finset.sum_bij (fun i _ => i+s)
  · intro i hi
    rwa [mem_support_iff, coeff_mul_X_pow, ← mem_support_iff]
  · intro a _ b _ he
    exact Nat.add_right_cancel he
  · intro j hj
    rw [mem_support_iff, coeff_mul_X_pow'] at hj
    split_ifs at hj with hs
    · exact ⟨j-s,mem_support_iff.mpr hj,by omega⟩
    · exact (hj rfl).elim
  · intro i _
    rw [coeff_mul_X_pow, Nat.cast_add]
    congr 2
    ring

/-- Explicit inputs from (17)–(21) at one plateau. -/
structure LocalData {r : ℕ} (b : ℕ → ℤ) (p k : ℕ) (U : Fin r → ℤ) (V : Fin r → ℕ) where
  G : ℤ[X]
  H : (ZMod p)[X]
  R : (ZMod p)[X]
  fact : G.map (Int.castRingHom (ZMod p)) = H * R
  constant : H.coeff 0 ≠ 0
  nonzero : R ≠ 0
  short : R.natDegree < k*p
  j : Fin r → ℕ
  W : Fin r → ℤ[X]
  shift : ∀ i, X^(k*p) ∣ W i
  identity : ∀ n : ℤ, act G (weighted b (Blocks.whole p U V k)) n =
    ∑ i : Fin r, act (W i) (weighted b (fun z => Ring.choose z (j i))) n

/-- The same P, D, denominator function and root list are fixed before selection. -/
theorem polynomial_from_local_data {P : Set ℕ} {a : ℕ → ℤ} {β C : ℝ}
    {D B r k : ℕ} {d : ℕ → ℕ} {U : Fin r → ℤ} {V : Fin r → ℕ}
    (hβ : 0 < β) (hdens : β = liminf (fun n : ℕ => Selection.theta P n / n) atTop)
    (hmod : ∀ p ∈ P, p.Prime → ∀ n, (p : ℤ) ∣ a (n + p) - a n)
    (hd : ∀ L > 0, 0 < d L ∧ Real.log (d L) ≤ C * L)
    (hV : ∀ i, 0 < V i) (hVD : ∀ i, V i ≤ D) (hU : ∀ i, |U i| ≤ (D : ℤ))
    (hrows : ∀ L p : ℕ, p.Prime → p ∈ P → B < p → p ≤ L → L < p^2 →
      ((d L).factorization p + 1)*p*(r*k+r+1) ≤ L →
      ∃ μ : ℕ → ℕ, μ (r*k*p) ≤ r*(d L).factorization p ∧
      (∀ t, r*k*p ≤ t → t+p ≤ L → μ (t+p) ≤ μ t) ∧
      ∀ K, r*k*p ≤ K → K+p ≤ L → μ K = μ (K+p) →
        Nonempty (LocalData (initial a) p k U V)) :
    (∀ j, D < j → initial a j = 0) ∧
      ∃ f : ℚ[X], ∀ n : ℕ, f.eval (n : ℚ) = (a n : ℚ) := by
  apply polynomial_of_certificates hmod
  intro T
  obtain ⟨L,p,hp,hP,hb,hL,hsq,hcap⟩ :=
    Selection.choose_prime P β hβ hdens d C hd (r*k+r+1) (B+T+D*(k+2)) (by omega)
  obtain ⟨μ,hmax,hstep,hloc⟩ := hrows L p hp hP (by omega) hL hsq hcap
  obtain ⟨K,hK,hK',heq⟩ := plateau hcap hmax hstep
  obtain ⟨z⟩ := hloc K hK hK' heq
  choose W hW using z.shift
  have hh : D*(p+k*p)+D < p^2 := by
    have hp' : D*(k+2) < p := by omega
    nlinarith [Nat.mul_lt_mul_of_pos_right hp' hp.pos, Nat.mul_le_mul_left D hp.one_le]
  refine ⟨p,hP,hp,by omega,⟨⟨r,k*p,z.G,W,z.j,Blocks.whole p U V k,
    low hp z.fact z.constant z.nonzero z.short,?_,?_⟩⟩⟩
  · intro m hm hmp hm0
    exact Blocks.whole_unit hp hV hVD hU hm hmp hh
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm0)
  · intro n
    rw [z.identity]
    apply Finset.sum_congr rfl
    intro i _
    rw [hW i, shift_act]


/-- The data furnished by integral division of a single falling factorial. -/
structure Division (r n d : ℕ) (Q : ℤ[X]) (R : ℕ → ℤ[X]) where
  A : ℕ → ℕ → ℤ[X]
  V : ℕ → ℤ[X]
  U : ℕ → ℤ[X]
  start : ∀ i, A 0 i = 0
  step : ∀ t < n, ∃ (D : ℕ) (B : ℤ[X]), D ≤ n ∧ ∀ i,
      A (t+1) i = (∑ j ∈ Finset.range (i+1), C (Q.coeff j) * A t (i-j)) +
        C (B.coeff i) * X ^ (D-r)
  clear : ∀ i j, (d : ℤ) * (V i).coeff j = n.factorial * (U i).coeff j
  eqn : ∀ i, C ((Q^n).coeff i) * Falling.fall ℤ n =
      Falling.layer (A n) R i + V i

theorem nonzero_reduction {P : ℤ[X]} {p : ℕ} (hP : P ≠ 0) (h : P.leadingCoeff.natAbs < p) :
    P.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro he
  have e := congrArg (fun f : (ZMod p)[X] => f.coeff P.natDegree) he
  simp only [coeff_map, coeff_natDegree, coeff_zero] at e
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd P.leadingCoeff p).mp e
  have ht := Int.natAbs_le_of_dvd_ne_zero hdiv (leadingCoeff_ne_zero.mpr hP)
  exact h.not_ge (by simpa using ht)

/-- Sections 4–5, including existence of a prime beyond any fixed finite exceptions. -/
theorem splitting_from_divisions {r : ℕ} {Q : ℤ[X]} {R : ℕ → ℤ[X]}
    {d : ℕ → ℕ} {B : ℝ} (hQ : Q ≠ 0) (hH : R 0 ≠ 0)
    (hq : Q.coeff 0 = (R 0).coeff r) (hdH : (R 0).natDegree ≤ r)
    (hd : ∀ n > 0, 0 < d n ∧ Real.log (d n) ≤ B * n)
    (hdiv : ∀ n, r ≤ n → 0 < n → Nonempty (Division r n (d n) Q R)) :
    (R 0).natDegree = r ∧ Q.eval 0 ≠ 0 ∧ ((R 0).map (Int.castRingHom ℚ)).Splits := by
  let A := max Q.leadingCoeff.natAbs (R 0).leadingCoeff.natAbs
  have haux (n : ℕ) (hn : r+1 ≤ n) (p : ℕ) (hp : p.Prime) (hA : A < p)
      (hv : (d n).factorization p < n.factorial.factorization p) :
      (R 0).natDegree = r ∧ Q.eval 0 ≠ 0 ∧
      (R 0).map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      ((R 0).map (Int.castRingHom (ZMod p))).Splits := by
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨a⟩ := hdiv n (by omega) (by omega)
    have h0 := nonzero_reduction hH (lt_of_le_of_lt (le_max_right _ _) hA)
    have h1 := nonzero_reduction hQ (lt_of_le_of_lt (le_max_left _ _) hA)
    obtain ⟨e,f,_,_,g⟩ := Falling.split_from_falling r n (d n) a.A R a.V a.U Q
      (hd n (by omega)).1.ne' hv h1 h0 hq hdH (by omega) a.start a.step a.clear a.eqn
    exact ⟨e,f,h0,g⟩
  have split : ((R 0).map (Int.castRingHom ℚ)).Splits := by
    apply Grid.splits_of_denominators (n₀ := r+1) (A := A) (B := B)
    intro n hn
    obtain ⟨he,hb⟩ := hd n (by omega)
    exact ⟨d n, he.ne', hb, fun p hp hA _ hv => (haux n hn p hp hA hv).2.2⟩
  let s := ∑ p ∈ Finset.range (A+1), Real.log p / p
  obtain ⟨n, hn⟩ := exists_nat_gt (max (r : ℝ) (Real.exp (s+B+3)))
  have hn' : r < n := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hn
  have hn0 : 0 < n := by omega
  obtain ⟨he,hb⟩ := hd n hn0
  have ex : ∃ p ∈ Grid.good n (d n), A < p := by
    by_contra! hm
    have small : ∑ p ∈ Grid.good n (d n), Real.log p / p ≤ s := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ =>
        div_nonneg (Real.log_natCast_nonneg p) (by positivity))
      exact fun p h => Finset.mem_range.mpr (Nat.lt_succ_of_le (hm p h))
    have large := Grid.good_mass hn0 he.ne' hb
    have hl := (Real.lt_log_iff_exp_lt (by exact_mod_cast hn0 : (0:ℝ) < n)).mpr
      (lt_of_le_of_lt (le_max_right _ _) hn)
    linarith
  obtain ⟨p,hm,hA⟩ := ex
  obtain ⟨hp,_,hv⟩ := Grid.good_prime hm
  obtain ⟨e,f,_⟩ := haux n hn' p hp hA hv
  exact ⟨e,f,split⟩

#print axioms splitting_from_divisions
#print axioms plateau
#print axioms low
#print axioms shift_act
#print axioms polynomial_from_local_data
end DirectionSeven.Join
