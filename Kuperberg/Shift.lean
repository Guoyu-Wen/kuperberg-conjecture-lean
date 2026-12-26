import Kuperberg.Join

/-!
Integer realization of (21) and the simultaneous shift of the right-hand
polynomials. All sequence identities are bilateral. The proof uses a fixed
integer multiple c of J at each step, cancelling c^s and the normalization
p^(rk) only after comparing the coordinates on independent selected rows.
-/

namespace DirectionSeven.Shift
open Polynomial Finset Tail
noncomputable section

variable {r k p K M s : ℕ} {U : Fin r → ℤ} {V : Fin r → ℕ} {b : ℕ → ℤ}
  {R : ℕ → ℤ[X]} {j : Fin r → ℕ} {G : ℤ[X]}

theorem act_add (P Q : ℤ[X]) (x : ℤ → ℤ) (n : ℤ) :
    act (P+Q) x n = act P x n + act Q x n := by
  exact Polynomial.sum_add_index P Q (fun i a => a * x (n+i))
    (fun _ => zero_mul _) (fun _ _ _ => add_mul ..)

theorem act_C_mul (c : ℤ) (P : ℤ[X]) (x : ℤ → ℤ) (n : ℤ) :
    act (C c * P) x n = c * act P x n := by
  rw [C_mul']
  change (c • P).sum (fun i a => a * x (n + i)) = _
  rw [Polynomial.sum_smul_index _ _ _ (fun _ => zero_mul _)]
  simp only [Polynomial.sum, act, mul_sum, mul_assoc]

theorem act_sub (P Q : ℤ[X]) (x : ℤ → ℤ) (n : ℤ) :
    act (P-Q) x n = act P x n - act Q x n := by
  rw [eq_sub_iff_add_eq, ← act_add, sub_add_cancel]

theorem act_add_seq (P : ℤ[X]) (x y : ℤ → ℤ) (n : ℤ) :
    act P (fun z => x z + y z) n = act P x n + act P y n := by
  simp only [act, mul_add, Finset.sum_add_distrib]

theorem act_mul_seq (P : ℤ[X]) (c : ℤ) (x : ℤ → ℤ) (n : ℤ) :
    act P (fun z => c * x z) n = c * act P x n := by
  rw [act, act, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem act_shift (P : ℤ[X]) (l : ℕ) (x : ℤ → ℤ) (n : ℤ) :
    act P (fun z => x (z+l)) n = act P x (n+l) := by
  unfold act
  exact sum_congr rfl fun _ _ => by rw [add_right_comm]

/-- Binomial column on the zero extension of b. -/
def col (b : ℕ → ℤ) (u : ℕ) := weighted b (fun z => Ring.choose z u)

def Good (b : ℕ → ℤ) (j : Fin r → ℕ) (G : ℤ[X]) (s : ℕ) (x : ℤ → ℤ) : Prop :=
  ∃ W : Fin r → ℤ[X], (∀ i, X^s ∣ W i) ∧
    ∀ n : ℤ, act G x n = ∑ i, act (W i) (col b (j i)) n

variable {x y : ℤ → ℤ}

theorem Good.zero : Good b j G s (fun _ => 0) := by
  exact ⟨fun _ => 0, fun _ => dvd_zero _, by simp [act]⟩

theorem Good.add (hx : Good b j G s x) (hy : Good b j G s y) :
    Good b j G s (fun n => x n + y n) := by
  obtain ⟨A,ha,ea⟩ := hx
  obtain ⟨B,hb,eb⟩ := hy
  refine ⟨fun i => A i + B i, fun i => dvd_add (ha i) (hb i), fun n => ?_⟩
  simp only [act_add_seq, ea, eb, act_add, sum_add_distrib]

theorem Good.scale (hx : Good b j G s x) (c : ℤ) :
    Good b j G s (fun n => c * x n) := by
  obtain ⟨A,ha,ea⟩ := hx
  refine ⟨fun i => C c * A i, fun i => dvd_mul_of_dvd_right (ha i) _, fun n => ?_⟩
  simp only [act_mul_seq, ea, mul_sum, act_C_mul]

theorem Good.sum {I : Finset ℕ} {f : ℕ → ℤ → ℤ} (h : ∀ u ∈ I, Good b j G s (f u)) :
    Good b j G s (fun n => ∑ u ∈ I, f u n) := by
  induction I using Finset.induction_on with
  | empty => simpa using (Good.zero (b := b) (j := j) (G := G) (s := s))
  | @insert u I hu ih =>
    simp only [sum_insert hu]
    exact (h u (mem_insert_self ..)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem Good.shift {l : ℕ} (hx : Good b j G 0 x) (hl : s ≤ l) :
    Good b j G s (fun n => x (n+l)) := by
  obtain ⟨A,_,ea⟩ := hx
  refine ⟨fun i => X^l * A i, fun _ => dvd_mul_of_dvd_left (pow_dvd_pow _ hl) _,
    fun n => ?_⟩
  simp only [act_shift, ea, Join.shift_act]

def Rows (b : ℕ → ℤ) (j : Fin r → ℕ) (G : ℤ[X]) (K : ℕ) : Prop :=
  ∀ u ≤ K, ∃ T : Fin r → ℤ[X], ∀ n : ℤ, act G (col b u) n =
    ∑ i, act (T i) (col b (j i)) n

def Independent (b : ℕ → ℤ) (j : Fin r → ℕ) : Prop :=
  ∀ T : Fin r → ℤ[X], (∀ n : ℤ, ∑ i, act (T i) (col b (j i)) n = 0) → ∀ i, T i = 0

/-- Uniqueness over the integral polynomial ring cancels *any* nonzero
scalar, including one divisible by p. -/
theorem cancel_scalar {c : ℤ} (hc : c ≠ 0) (hind : Independent b j)
    (h0 : Good b j G 0 x) (hs : Good b j G s (fun n => c * x n)) :
    Good b j G s x := by
  obtain ⟨A,_,ha⟩ := h0
  obtain ⟨B,hb,eb⟩ := hs
  have he : ∀ i, C c * A i - B i = 0 := by
    apply hind (fun i => C c * A i - B i)
    intro n
    simp only [act_sub, act_C_mul, sum_sub_distrib, ← mul_sum, ← ha, ← eb, act_mul_seq,
      sub_self]
  refine ⟨A, fun i => X_pow_dvd_iff.mpr ?_, ha⟩
  intro d hd
  have h := X_pow_dvd_iff.mp (hb i) d hd
  rw [← sub_eq_zero.mp (he i), coeff_C_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hc

#print axioms cancel_scalar

/-- Binomial expansion on natural inputs for an integer-valued polynomial
given by a single integer denominator. -/
theorem expand {f : ℤ → ℤ} {P : ℤ[X]} {a : ℤ}
    (ha : a ≠ 0) (hP : P.natDegree ≤ K) (hf : ∀ z : ℤ, P.eval z = a * f z) :
    ∃ A : ℕ → ℤ, ∀ m : ℕ, f m =
      ∑ u ∈ range (K+1), A u * Ring.choose (m : ℤ) u := by
  let g := fun m : ℕ => f m
  have hv (u : ℕ) (hu : K < u) : initial g u = 0 := by
    have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (hP.trans_lt hu)) 0
    simp only [fwdDiff_iter_eq_sum_shift, Pi.zero_apply, zero_add, nsmul_eq_mul, mul_one,
      zsmul_eq_mul, hf] at h
    apply mul_left_cancel₀ ha
    simp only [initial, fwdDiff_iter_eq_sum_shift, zero_add, nsmul_eq_mul, mul_one,
      zsmul_eq_mul, mul_zero, mul_sum, g]
    convert h using 1
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  refine ⟨initial g, fun m => ?_⟩
  have e := newton g m
  change g m = _
  simp only [Ring.choose_natCast, mul_comm (initial g _)]
  rw [e]
  rcases le_total m K with h | h
  · apply sum_subset (range_mono (by omega))
    intro u _ hu
    rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hu; omega), Nat.cast_zero, zero_mul]
  · symm
    apply sum_subset (range_mono (by omega))
    intro u _ hu
    rw [hv u (by rw [mem_range] at hu; omega), mul_zero]

theorem good_poly {f : ℤ → ℤ} {P : ℤ[X]} {a : ℤ}
    (hrow : Rows b j G K) (ha : a ≠ 0) (hP : P.natDegree ≤ K)
    (hf : ∀ z : ℤ, P.eval z = a * f z) :
    Good b j G 0 (weighted b f) := by
  obtain ⟨A,hA⟩ := expand ha hP hf
  have e : weighted b f = fun n => ∑ u ∈ range (K+1), A u * col b u n := by
    funext n
    by_cases h : 0 ≤ n
    · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le h
      simp only [col, weighted, hA, sum_mul, mul_assoc]
    · simp [col, weighted, h]
  rw [e]
  apply Good.sum (f := fun u n => A u * col b u n)
  intro u hu
  obtain ⟨T,hT⟩ := hrow u (Nat.le_of_lt_succ (mem_range.mp hu))
  have hb : Good b j G 0 (col b u) := ⟨T,by simp,hT⟩
  exact hb.scale _

def J (U : Fin r → ℤ) (V : Fin r → ℕ) : ℤ[X] :=
  ∏ i, (C (V i : ℤ) * X - C (U i))

theorem J_eval (n : ℤ) :
    (J U V).eval n = Blocks.linearProduct U V n := by
  simp [J, Blocks.linearProduct, eval_prod]

theorem J_degree (U : Fin r → ℤ) (V : Fin r → ℕ) : (J U V).natDegree ≤ r := by
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin r, (1 : ℕ) := by
      apply sum_le_sum
      intro i _
      exact (natDegree_sub_le _ _).trans
        (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
    _ = r := by simp

def translate (P : ℤ[X]) (w : ℤ) : ℤ[X] := P.comp (X + C w)

theorem translate_degree (P : ℤ[X]) (w : ℤ) : (translate P w).natDegree ≤ P.natDegree := by
  refine natDegree_comp_le.trans ?_
  have h : (X + C w : ℤ[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (by simp)
  exact (Nat.mul_le_mul_left P.natDegree h).trans (by simp)

theorem translate_eval (P : ℤ[X]) (w n : ℤ) :
    (translate P w).eval n = P.eval (n+w) := by
  simp [translate, eval_comp]

theorem good_whole (hp : p.Prime) (hV : ∀ i, 0 < V i) (hVp : ∀ i, V i < p)
    (hK : r*k*p ≤ K) (hrow : Rows b j G K) :
    Good b j G 0 (weighted b (Blocks.whole p U V k)) := by
  apply good_poly (P := ∏ t ∈ range (k*p), translate (J U V) t)
    (a := (p : ℤ)^(r*k)) hrow (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
  · refine (natDegree_prod_le _ _).trans (le_trans ?_ hK)
    calc
      _ ≤ ∑ _t ∈ range (k*p), r := by
        exact sum_le_sum fun _ _ => (translate_degree _ _).trans (J_degree U V)
      _ = r*k*p := by simp; ring
  · intro z
    simp only [eval_prod, translate_eval, J_eval, Blocks.whole_eq hp hV hVp]

#print axioms expand
#print axioms good_whole

/-- The factors still to be applied after the first t steps. -/
def rest (U : Fin r → ℤ) (V : Fin r → ℕ) (c : ℤ) (t m : ℕ) (n : ℤ) :=
  ∏ h ∈ range m, c * Blocks.linearProduct U V (n + t + h)

theorem rest_succ (c : ℤ) (t m : ℕ) (n : ℤ) :
    rest U V c t (m+1) n =
      rest U V c (t+1) m n * (c * Blocks.linearProduct U V (n+t)) := by
  unfold rest
  rw [prod_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, add_assoc,
    add_comm (1 : ℤ)]

def stage (b : ℕ → ℤ) (U : Fin r → ℤ) (V : Fin r → ℕ) (c : ℤ)
    (t m l : ℕ) (P : ℤ[X]) (n : ℤ) : ℤ :=
  rest U V c t m n * weighted b P.eval (n+l)

/-- All terms whose shift l is already larger than t just absorb a factor. -/
theorem stage_absorb (c : ℤ) (t m l : ℕ) (P : ℤ[X]) :
    stage b U V c t (m+1) l P = fun n =>
      c * stage b U V c (t+1) m l (P * translate (J U V) ((t : ℤ) - l)) n := by
  funext n
  have e : n + (l : ℤ) + ((t : ℤ) - l) = n + t := by ring
  rw [stage, rest_succ, stage, weighted, weighted, eval_mul, translate_eval, e, J_eval]
  ring

/-- At shift t the zero-shift part of the recurrence is exactly the new
factor. Every other term has shift t+u+1, strictly exceeding t. -/
theorem stage_recur {c d : ℤ}
    (hrec : ∀ n : ℤ, ∑ u ∈ range (M+1), weighted b (R u).eval (n+u) = 0)
    (hJ : ∀ n : ℤ, c * Blocks.linearProduct U V n = d * (R 0).eval n)
    (t m : ℕ) (P : ℤ[X]) :
    stage b U V c t (m+1) t P = fun n =>
      -d * ∑ u ∈ range M, stage b U V c (t+1) m (t+(u+1))
        (translate P (-((u+1 : ℕ) : ℤ)) * R (u+1)) n := by
  funext n
  have hr := hrec (n+t)
  rw [sum_range_succ', Nat.cast_zero, add_zero, add_eq_zero_iff_eq_neg'] at hr
  have e (u : ℕ) :
      stage b U V c (t+1) m (t+(u+1)) (translate P (-((u+1 : ℕ) : ℤ)) * R (u+1)) n =
      (rest U V c (t+1) m n * P.eval (n+t)) *
        weighted b (R (u+1)).eval (n+t+↑(u+1)) := by
    rw [stage, weighted, weighted, eval_mul, translate_eval, Nat.cast_add t,
      ← add_assoc n, add_neg_cancel_right]
    ring
  simp only [e, ← mul_sum]
  rw [← neg_eq_iff_eq_neg.mpr hr, stage, rest_succ, hJ, weighted, weighted]
  ring

/-- The number m of factors left decreases by one at each step. The degree
budget increases from rt to r(t+1), with the terminal budget rs ≤ K. -/
theorem good_stage {c d : ℤ}
    (hdeg : ∀ u ≤ M, (R u).natDegree ≤ r)
    (hrec : ∀ n : ℤ, ∑ u ∈ range (M+1), weighted b (R u).eval (n+u) = 0)
    (hJ : ∀ n : ℤ, c * Blocks.linearProduct U V n = d * (R 0).eval n)
    (hrow : Rows b j G K) (hK : r*s ≤ K)
    {m t l : ℕ} (ht : t + m = s) (hl : t ≤ l)
    {P : ℤ[X]} (hP : P.natDegree ≤ r*t) :
    Good b j G s (stage b U V c t m l P) := by
  induction m generalizing t l P with
  | zero =>
    rw [Nat.add_zero] at ht
    subst t
    have h := good_poly (P := P) (f := P.eval) hrow one_ne_zero
      (hP.trans hK) (fun _ => (one_mul _).symm)
    unfold stage
    simpa only [rest, range_zero, prod_empty, one_mul] using h.shift hl
  | succ m ih =>
    have ht' : t + 1 + m = s := by omega
    rcases hl.eq_or_lt with rfl | hl
    · rw [stage_recur hrec hJ]
      apply Good.scale
      apply Good.sum (f := fun u => stage b U V c (t+1) m (t+(u+1))
        (translate P (-((u+1 : ℕ) : ℤ)) * R (u+1)))
      intro u hu
      apply ih ht' (by omega)
      rw [Nat.mul_succ]
      exact (natDegree_mul_le).trans (Nat.add_le_add
        ((translate_degree _ _).trans hP) (hdeg _ (mem_range.mp hu)))
    · rw [stage_absorb]
      apply Good.scale
      apply ih ht' hl
      rw [Nat.mul_succ]
      exact natDegree_mul_le.trans (Nat.add_le_add hP
        ((translate_degree _ _).trans (J_degree U V)))

#print axioms good_stage

/-- Both conclusions of (21), including the full X^(kp) divisibility in ℤ[X]. -/
theorem shift_identity (hp : p.Prime) (hV : ∀ i, 0 < V i) (hVp : ∀ i, V i < p)
    (hK : r*k*p ≤ K) (hdeg : ∀ t ≤ M, (R t).natDegree ≤ r)
    (hrec : ∀ n : ℤ, ∑ t ∈ range (M+1), weighted b (R t).eval (n+t) = 0)
    (hJ : ∃ c d : ℤ, c ≠ 0 ∧ ∀ n : ℤ, c * Blocks.linearProduct U V n = d * (R 0).eval n)
    (hrow : Rows b j G K) (hind : Independent b j) :
    ∃ W : Fin r → ℤ[X], (∀ i, X^(k*p) ∣ W i) ∧
      ∀ n : ℤ, act G (weighted b (Blocks.whole p U V k)) n =
        ∑ i, act (W i) (weighted b (fun z => Ring.choose z (j i))) n := by
  obtain ⟨c,d,hc,he⟩ := hJ
  have h0 := good_whole (U := U) hp hV hVp hK hrow
  have h1 := good_stage (s := k*p) (m := k*p) (t := 0) (l := 0) (P := 1)
    hdeg hrec he hrow (by rwa [← Nat.mul_assoc]) (by simp) le_rfl (by simp)
  have hf : stage b U V c 0 (k*p) 0 1 = fun n =>
      (c^(k*p) * (p : ℤ)^(r*k)) * weighted b (Blocks.whole p U V k) n := by
    funext n
    simp only [stage, rest, weighted, Nat.cast_zero, add_zero, eval_one, one_mul,
      prod_mul_distrib, prod_const, card_range, Blocks.whole_eq hp hV hVp, mul_assoc]
  rw [hf] at h1
  exact cancel_scalar (mul_ne_zero (pow_ne_zero _ hc)
    (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))) hind h0 h1

theorem local_data {H A : (ZMod p)[X]}
    (hp : p.Prime) (hV : ∀ i, 0 < V i) (hVp : ∀ i, V i < p)
    (hK : r*k*p ≤ K) (hdeg : ∀ t ≤ M, (R t).natDegree ≤ r)
    (hrec : ∀ n : ℤ, ∑ t ∈ range (M+1), weighted b (R t).eval (n+t) = 0)
    (hJ : ∃ c d : ℤ, c ≠ 0 ∧ ∀ n : ℤ, c * Blocks.linearProduct U V n = d * (R 0).eval n)
    (hrow : Rows b j G K) (hind : Independent b j)
    (hfact : G.map (Int.castRingHom (ZMod p)) = H*A)
    (hH : H.coeff 0 ≠ 0) (hA : A ≠ 0) (hshort : A.natDegree < k*p) :
    Nonempty (Join.LocalData b p k U V) := by
  obtain ⟨W,hW,he⟩ := shift_identity hp hV hVp hK hdeg hrec hJ hrow hind
  exact ⟨⟨G,H,A,hfact,hH,hA,hshort,j,W,hW,he⟩⟩

#print axioms shift_identity
#print axioms local_data
end
end DirectionSeven.Shift
