import Kuperberg.ShiftRows

/-!
The inverse direction of (18) follows from uniqueness on the selected rows.
Use it before reduction modulo p, with the expansion (19) on both sides.
-/

namespace DirectionSeven.Shift
open Polynomial Finset Tail
noncomputable section

variable {r p K : ℕ} {b : ℕ → ℤ} {j : Fin r → ℕ} {U : ℕ → Fin r → ℤ[X]}
  {P G : ℤ[X]} {x y : ℤ → ℤ} {A B : Fin r → ℤ[X]}

def Rep (b : ℕ → ℤ) (j : Fin r → ℕ) (G : ℤ[X]) (x : ℤ → ℤ)
    (A : Fin r → ℤ[X]) : Prop :=
  ∀ n : ℤ, act G x n = ∑ i, act (A i) (col b (j i)) n

theorem Rep.unique (hx : Rep b j G x A) (hy : Rep b j G y B)
    (hind : Independent b j) (he : ∀ n : ℤ, x n = y n) :
    ∀ i, A i = B i := by
  have h : ∀ i, A i - B i = 0 := by
    apply hind (fun i => A i - B i)
    intro n
    simp only [act_sub, sum_sub_distrib, ← hx n, ← hy n, funext he, sub_self]
  exact fun i => sub_eq_zero.mp (h i)

theorem Rep.apply (hx : Rep b j G x A) (Q : ℤ[X]) :
    Rep b j G (act Q x) (fun i => Q * A i) := by
  intro n
  rw [act_comm, funext hx,
    act_sum_seq Q univ (fun i => act (A i) (col b (j i)))]
  simp only [act_mul]

theorem Rep.sum {ι : Type*} {I : Finset ι} (f : ι → ℤ → ℤ)
    (a : ι → Fin r → ℤ[X]) (h : ∀ u ∈ I, Rep b j G (f u) (a u)) :
    Rep b j G (fun n => ∑ u ∈ I, f u n) (fun i => ∑ u ∈ I, a u i) := by
  intro n
  rw [act_sum_seq G I f]
  simp only [act_sum]
  symm
  rw [sum_comm]
  symm
  exact sum_congr rfl fun u hu => h u hu n

/-- Exact shape of the expansion theorem (19). -/
def Expansion : Prop :=
  ∀ (P : ℤ[X]) (m p : ℕ), ∃ A : ℕ → ℤ[X],
    A (m+p) = C ((m+p).choose p : ℤ) * P ∧
    (P.map (Int.castRingHom (ZMod p)) = 0 →
      ∀ u, (A u).map (Int.castRingHom (ZMod p)) = 0) ∧
    ∀ (b : ℕ → ℤ) (n : ℤ), Ring.choose n p * act P (col b m) n =
      ∑ u ∈ range (m+p+1), act (A u) (col b u) n

theorem rep_expansion (hp : p.Prime) (h : Minors.Chosen p K U)
    (hP : P ≠ 0) (hcol : Coordinates b U P (K+p))
    {m : ℕ} (hm : m ≤ K) {Q : ℤ[X]} {a : ℕ → ℤ[X]}
    (he : ∀ n : ℤ, Ring.choose n p * act Q (col b m) n =
      ∑ u ∈ range (m+p+1), act (a u) (col b u) n) :
    Rep b h.J h.G (fun n => Ring.choose n p * act Q (col b m) n)
      (fun i => ∑ u ∈ range (m+p+1), a u * h.T u i) := by
  rw [funext he]
  apply Rep.sum (fun u => act (a u) (col b u)) (fun u i => a u * h.T u i)
  intro u hu
  have hu' : u ≤ K+p := by rw [mem_range] at hu; omega
  have hr : Rep b h.J h.G (col b u) (h.T u) := row_identity hp h hP hcol hu'
  exact hr.apply _

#print axioms Rep.unique
#print axioms rep_expansion

theorem integral_expansion (hp : p.Prime) (h : Minors.Chosen p K U)
    (hP : P ≠ 0) (hcol : Coordinates b U P (K+p))
    (hfree : ∀ N, Frame.Free b r N) (hexp : Expansion) {q : ℕ} (hq : q ≤ K) :
    ∃ (a : ℕ → ℤ[X]) (d : Fin r → ℕ → ℤ[X]),
      a (q+p) = C ((q+p).choose p : ℤ) * h.G ∧
      (∀ k, (h.T q k).map (Int.castRingHom (ZMod p)) = 0 →
        ∀ u, (d k u).map (Int.castRingHom (ZMod p)) = 0) ∧
      ∀ i, (∑ u ∈ range (q+p+1), a u * h.T u i) =
        ∑ k, ∑ u ∈ range (h.J k+p+1), d k u * h.T u i := by
  obtain ⟨a,ha,_,ea⟩ := hexp h.G q p
  choose d _ hd ed using fun k => hexp (h.T q k) (h.J k) p
  refine ⟨a,d,ha,hd,?_⟩
  have hl := rep_expansion hp h hP hcol hq (ea b)
  have hr := Rep.sum (I := univ)
    (fun k n => Ring.choose n p * act (h.T q k) (col b (h.J k)) n)
    (fun k i => ∑ u ∈ range (h.J k+p+1), d k u * h.T u i)
    (fun k _ => rep_expansion hp h hP hcol (h.bound k) (ed k b))
  apply hl.unique hr (independent_of_chosen hp h hfree hcol)
  intro n
  rw [row_identity hp h hP hcol (hq.trans (Nat.le_add_right _ _)), mul_sum]

/-- Base-p digit descent of the chosen indices, using only h.J i < p². -/
theorem bound (hp : p.Prime) (h : Minors.Chosen p K U)
    (hP : P ≠ 0) (hcol : Coordinates b U P (K+p))
    (hfree : ∀ N, Frame.Free b r N) (hK : K < p^2) (hexp : Expansion) :
    ∀ i, h.J i < r*p := by
  let : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  let T := fun u i => (h.T u i).map φ
  let G := h.G.map φ
  have hg : G ≠ 0 := h.nonzero
  have ht : ∀ u i, u < h.J i → T u i = 0 := fun _ _ hu => h.earlier_zero hu
  apply Descent.bound_of_descent hp.pos
  intro i hi
  let q := h.J i - p
  have hq : q ≤ K := (Nat.sub_le _ _).trans (h.bound i)
  have he : q + p = h.J i := Nat.sub_add_cancel hi
  obtain ⟨a,d,ha,hd,hrel⟩ := integral_expansion hp h hP hcol hfree hexp hq
  let D := fun k u => (d k u).map φ
  have eqn : (∑ u ∈ range (h.J i + 1), (a u).map φ * T u i) =
      ∑ k, ∑ u ∈ range (h.J k+p+1), D k u * T u i := by
    have hm := congrArg (Polynomial.map φ) (hrel i)
    simp only [he, Polynomial.map_sum, Polynomial.map_mul] at hm
    exact hm
  have hv : (∑ u ∈ range (h.J i), (a u).map φ * T u i) = 0 :=
    sum_eq_zero fun u hu => by rw [ht _ _ (mem_range.mp hu), mul_zero]
  have htop : (a (h.J i)).map φ = ((h.J i).choose p : (ZMod p)[X]) * G := by
    rw [he] at ha
    rw [ha, Polynomial.map_mul, Polynomial.map_C]
    simp only [φ, map_natCast]
    rfl
  have hdiag : T (h.J i) i = G := congrArg (Polynomial.map φ) (h.diag i)
  rw [sum_range_succ, hv, zero_add, htop, hdiag, mul_assoc, ← sq] at eqn
  apply Descent.descent_step hp hg ht hi ((h.bound i).trans_lt hK) D _ eqn
  intro k hk u _
  exact hd k (ht _ _ hk) u

#print axioms integral_expansion
#print axioms bound
end
end DirectionSeven.Shift
