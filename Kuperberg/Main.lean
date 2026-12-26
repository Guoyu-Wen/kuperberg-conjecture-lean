import Kuperberg.Minimal
import Kuperberg.Recurrence
import Kuperberg.RootList
import Kuperberg.ShiftDescent
import Kuperberg.Raise
import Kuperberg.Low
import Kuperberg.RealCutoff

/-!
Direction seven. From the three hypotheses alone, construct a single polynomial
on all of ℕ. This file uses only the elementary route in this directory and Mathlib.
-/

namespace DirectionSeven
open Polynomial Filter Tail
open scoped ENNReal

private theorem local_data {b : ℕ → ℤ} {r M K L p : ℕ} {c : Recurrence.Data b r M}
    (q : ∀ L, Recurrence.Pack c L) (hfree : ∀ N, Frame.Free b r N)
    (hp : p.Prime) (hQ : ¬ (p:ℤ) ∣ c.Q.eval 0) (hsq : L < p^2)
    (hK : r*(r^2*M+1)*p ≤ K) (hL : K+p ≤ L)
    (h : Minors.Chosen p K (Minors.extend (q L).U))
    {U : Fin r → ℤ} {V : Fin r → ℕ} (hV : ∀ i, 0 < V i) (hVp : ∀ i, V i < p)
    (hJ : ∃ u v : ℤ, u ≠ 0 ∧ ∀ n : ℤ, u * Blocks.linearProduct U V n = v * (c.R 0).eval n) :
    Nonempty (Join.LocalData b p (r^2*M+1) U V) := by
  let P := C ((q L).d : ℤ) * c.Q^L
  have hP : P ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr (by exact_mod_cast (q L).hd.ne')) (pow_ne_zero _ c.hQ)
  have hcol : Shift.Coordinates b (Minors.extend (q L).U) P (K+p) := by
    intro u hu n
    rw [Minors.extend_le _ (hu.trans hL)]
    exact (q L).act_identity ⟨u, Nat.lt_succ_of_le (hu.trans hL)⟩ n
  have hj := Shift.bound hp h hP hcol hfree (by omega) Raise.expansion
  have hl : r*p ≤ L := by
    have hh : r ≤ r*(r^2*M+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact (Nat.mul_le_mul_right p hh).trans (by omega)
  have hd : r*M*(r*p) < (r^2*M+1)*p := by
    have := hp.pos
    nlinarith
  obtain ⟨H,A,hfact,hH,hA,hshort⟩ := Low.from_rows hp hQ (q (r*p)).hd hl h hj hd
    (q (r*p)).hdeg ((q (r*p)).compatible (q L) hl)
  exact Shift.local_data hp hV hVp hK (fun t _ => c.deg t) c.rel hJ
    (Shift.rows_of_chosen hp h hP hcol) (Shift.independent_of_chosen hp h hfree hcol)
    hfact hH hA hshort

/-- The fixed prime set is used both for the row bound and for final selection.
No assumption about a density limit or congruences at prime powers. -/
theorem truncation {P : Set ℕ} {a : ℕ → ℤ} {β : ℝ}
    (hb : 0 < β) (hd : β = liminf (fun n : ℕ => Selection.theta P n / n) atTop)
    (hc : ∀ p : ℕ, p.Prime → p ∈ P → ∀ n, (p : ℤ) ∣ a (n+p) - a n)
    (hg : limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1/(n:ℝ))) atTop <
      ENNReal.ofReal (Real.exp β)) :
    (∃ D, ∀ j, D < j → initial a j = 0) ∧
      ∃ f : ℚ[X], ∀ n : ℕ, f.eval (n : ℚ) = (a n : ℚ) := by
  by_cases hz : initial a = 0
  · have h : ∀ j, 0 < j → initial a j = 0 := by simp [hz]
    exact ⟨⟨0,h⟩,interpolant (initial a) 0,eval_interpolant (newton a) h⟩
  have hf := Frame.frame_bound (P := P) (a := a) hc hb hd hg
  obtain ⟨r,M,⟨c⟩,hfree⟩ := Minimal.data hf hz
  let q (L : ℕ) := Classical.choice (Recurrence.build c L)
  obtain ⟨B,hsize,hdeg,hQ,hsplit⟩ := Recurrence.estimates q hf hfree
  obtain ⟨U,V,D,hV,hVD,hU,hJ⟩ := RootList.of_splits c.hH hdeg hsplit
  let k := r^2*M+1
  suffices hh : (∀ j, D < j → initial a j = 0) ∧
      ∃ f : ℚ[X], ∀ n : ℕ, f.eval (n : ℚ) = (a n : ℚ) from ⟨⟨D,hh.1⟩,hh.2⟩
  apply Join.polynomial_from_local_data (B := (c.Q.eval 0).natAbs + D) (k := k)
    (d := fun L => (q L).d) hb hd (fun p hP hp => hc p hp hP) hsize hV hVD hU
  intro L p hp _ hpB _ hsq hcap
  have hpQ : ¬ (p : ℤ) ∣ c.Q.eval 0 := by
    intro h
    have hx := Int.natAbs_le_of_dvd_ne_zero h hQ
    rw [Int.natAbs_natCast] at hx
    omega
  have hm : r ≤ r*k*p := (Nat.le_mul_of_pos_right _ (show 0 < k by dsimp [k]; omega)).trans
    (Nat.le_mul_of_pos_right _ hp.pos)
  have hrL : r ≤ L := by
    have hx : r ≤ r*k+r+1 := by omega
    have hy := Nat.le_mul_of_pos_left (r*k+r+1)
      (show 0 < ((q L).d.factorization p + 1)*p from Nat.mul_pos (Nat.succ_pos _) hp.pos)
    exact hx.trans (hy.trans hcap)
  have hinit := Minors.initial hp hrL (q L).hd hpQ (q L).upper (q L).diagonal
  obtain ⟨μ,hmax,hstep,hget⟩ := Minors.select (L := L) _ hm hinit
  refine ⟨μ,hmax,hstep,fun K hK hL heq => ?_⟩
  obtain ⟨h⟩ := hget K hK hL heq
  exact local_data q hfree hp hpQ hsq hK hL h hV (fun i => (hVD i).trans_lt (by omega)) hJ

/-- The full theorem. The extended-real limsup also treats unbounded root growth. -/
theorem positive_liminf (P : Set ℕ) (a : ℕ → ℤ)
    (hd : 0 < liminf (fun n : ℕ => Selection.theta P n / n) atTop)
    (hc : ∀ p : ℕ, p.Prime → p ∈ P → ∀ n, (p : ℤ) ∣ a (n+p) - a n)
    (hg : limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1/(n:ℝ))) atTop <
      ENNReal.ofReal (Real.exp (liminf (fun n : ℕ => Selection.theta P n / n) atTop))) :
    ∃ f : ℚ[X], ∀ n : ℕ, f.eval (n : ℚ) = (a n : ℚ) :=
  (truncation hd rfl hc hg).2


/-- The real cutoff in the paper. Both the quantified simultaneous divisibility
and the single rational polynomial are part of the conclusion. -/
theorem real_cutoff (P : Set ℕ) (a : ℕ → ℤ) (β : ℝ)
    (hd : β = liminf (fun x : ℝ => Selection.theta P ⌊x⌋₊ / x) atTop)
    (hb : 0 < β)
    (hc : ∀ p : ℕ, p.Prime → p ∈ P → ∀ n, (p : ℤ) ∣ a (n+p) - a n)
    (hg : limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1/(n:ℝ))) atTop <
      ENNReal.ofReal (Real.exp β)) :
    (∃ D : ℕ, ∀ U : ℕ, ∃ p ∈ P, p.Prime ∧ U < p ∧
      ∀ j, D < j → (p : ℤ) ∣ initial a j) ∧
      ∃ f : ℚ[X], ∀ n : ℕ, f.eval (n : ℚ) = (a n : ℚ) := by
  have eqn := hd.trans (RealCutoff.liminf_eq P)
  obtain ⟨⟨D,ht⟩,hf⟩ := truncation hb eqn hc hg
  refine ⟨⟨D,fun U => ?_⟩,hf⟩
  obtain ⟨_,p,hp,hP,hU,_⟩ := Selection.choose_prime P β hb eqn
    (fun _ => 1) 0 (fun L _ => by simp) 1 U (by decide)
  exact ⟨p,hP,hp,hU,fun j hj => by rw [ht j hj]; exact dvd_zero _⟩

#check positive_liminf
#check real_cutoff
#print axioms real_cutoff
#print axioms local_data
#print axioms truncation
#print axioms positive_liminf
end DirectionSeven
