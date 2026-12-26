import Kuperberg.Power

namespace DirectionSeven.Frame
open Rows Tail Power Filter
open scoped ENNReal

def entry (b : ℕ → ℤ) {r N : ℕ} (i : Fin r × Fin N) (n : ℤ) :=
  weighted b (fun z => z^i.1.val) (n+i.2.val)

def Free (b : ℕ → ℤ) (r N : ℕ) := LinearIndependent ℚ
  (fun i : Fin r × Fin N => fun n : ℤ => (entry b i n : ℚ))

def Small (b : ℕ → ℤ) (r N : ℕ) (Z : ℝ) :=
  ∃ (A : Matrix (Fin r × Fin N) (Fin r × Fin N) ℤ) (m : Fin r × Fin N → ℤ),
    (∀ i j, A i j = entry b j (m i)) ∧ A.det ≠ 0 ∧ Real.log |(A.det : ℝ)| ≤ Z

def FrameBound (b : ℕ → ℤ) : Prop :=
  ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ r : ℕ, ∃ D : ℕ, ∀ N ≥ 1, Free b r N →
    ((r*N:ℕ) : ℝ) ≤ K*((D+N:ℕ):ℝ) ∧ Small b r N (C * ((D+N:ℕ):ℝ)^2)

variable {b : ℕ → ℤ} {r N R : ℕ}

def S (i : Fin (r*N)) := (finProdFinEquiv.symm i : Fin r × Fin N).2.val
def J (i : Fin (r*N)) := (finProdFinEquiv.symm i : Fin r × Fin N).1.val
def rawGrid (R : ℕ) (b : ℕ → ℤ) (r N : ℕ) :=
  raw R b (@S r N) (fun i n => (n:ℤ)^(@J r N i))

theorem raw_eq (v : ℕ) (j : Fin (r*N)) :
    rawGrid R b r N v j = entry b (finProdFinEquiv.symm j : Fin r × Fin N) (v - (R:ℤ)) := by
  unfold rawGrid raw entry weighted
  change (if R ≤ v + S j then ((v + S j - R : ℕ):ℤ) ^ J j * b (v + S j - R) else 0) =
    ((v:ℤ) - R + S j) ^ J j * (if 0 ≤ (v:ℤ) - R + S j then b ((v:ℤ) - R + S j).toNat else 0)
  split_ifs with h h'
  · rw [show (((v + S j - R : ℕ):ℤ)) = (v:ℤ) - R + S j by omega,
      show ((v:ℤ) - R + S j).toNat = v + S j - R by omega]
  · omega
  · omega
  · rw [mul_zero]

theorem raw_free (h : Free b r N) (hN : N ≤ R) :
    Rows.Independent (rawGrid R b r N) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  let e : Fin (r*N) ≃ Fin r × Fin N := finProdFinEquiv.symm
  have he : ∑ i : Fin r × Fin N, c (e.symm i) • (fun n : ℤ => (entry b i n : ℚ)) = 0 := by
    rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply]
    ext n
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    by_cases hn : 0 ≤ n+(R:ℤ)
    · have ht := congrFun hc (n+R).toNat
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, raw_eq,
        Int.toNat_of_nonneg hn, add_sub_cancel_right] at ht
      exact ht
    · apply Finset.sum_eq_zero
      intro i _
      have hi := (e i).2.isLt
      simp [entry, weighted, show ¬ 0 ≤ n + ((e i).2.val:ℤ) by omega]
  simpa using (Fintype.linearIndependent_iff.mp h (fun i => c (e.symm i)) he (e j))

theorem frame_bound {P : Set ℕ} {a : ℕ → ℤ} {β : ℝ}
    (ha : Periods P a) (hb : 0 < β)
    (hd : β = liminf (fun n : ℕ => theta P n / n) atTop)
    (hg : limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1/(n:ℝ))) atTop <
      ENNReal.ofReal (Real.exp β)) :
    FrameBound (initial a) := by
  obtain ⟨B,t,ht,htb,henv⟩ := envelope hb hg
  obtain ⟨w,htw,hwb⟩ := exists_between htb
  obtain ⟨u,hwu,hub⟩ := exists_between hwb
  have hw := ht.trans htw
  obtain ⟨K,_,C,hK,_,hC,hr⟩ := rank_and_minor ha hw.le hwu
    (show 0 ≤ 2+w by positivity) (hub.trans_eq hd)
  refine ⟨K,C,hK,hC,fun r => ?_⟩
  obtain ⟨D,hD⟩ := transformed ht henv htw r
  refine ⟨D,fun N hN hi => ?_⟩
  let R := D+N
  have hR : N ≤ R := Nat.le_add_left _ _
  have hh := hD (@S r N) (@J r N) (Nat.le_add_right D N)
    (fun j => (Nat.le_of_lt (Fin.isLt _)).trans hR) (fun j => Fin.isLt _)
  obtain ⟨hsize,m,_,hne,_,hlog⟩ := hr (r*N) R (@S r N) (fun j n => (n:ℤ)^(@J r N j))
    (hN.trans hR) (raw_free hi hR) hh
  let e : Fin r × Fin N ≃ Fin (r*N) := finProdFinEquiv
  let A := minor (rawGrid R (initial a) r N) m
  refine ⟨hsize, A.submatrix e e, fun i => (m (e i) : ℤ) - R, ?_, ?_, ?_⟩
  · intro i j
    change rawGrid _ _ _ _ _ _ = _
    rw [raw_eq]
    simp [e]
  · rw [Matrix.det_submatrix_equiv_self]; exact hne
  · rw [Matrix.det_submatrix_equiv_self]; exact hlog

theorem some_relation (hf : FrameBound b) : ∃ r N, ¬ Free b r N := by
  obtain ⟨K,_,hK,_,h⟩ := hf
  obtain ⟨r,hr⟩ := exists_nat_gt (2*K)
  obtain ⟨D,hD⟩ := h r
  refine ⟨r,D+1,fun h0 => ?_⟩
  have he := (hD (D+1) (Nat.succ_pos _) h0).1
  push_cast at he
  nlinarith [mul_lt_mul_of_pos_right hr (by positivity : (0:ℝ) < (D:ℝ)+1)]

theorem small_minors (hf : FrameBound b) (h : ∀ N, Free b r N) (M : ℕ) :
    ∃ C : ℝ, ∀ L : ℕ, 0 < L → Small b r (M*L+L) (C * (L:ℝ)^2) := by
  obtain ⟨_,B,_,hB,hf'⟩ := hf
  obtain ⟨D,hD⟩ := hf' r
  refine ⟨B*((D:ℝ)+M+1)^2,fun L hL => ?_⟩
  obtain ⟨A,m,hm,hne,hs⟩ := (hD (M*L+L) (by omega) (h _)).2
  refine ⟨A,m,hm,hne,hs.trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  push_cast
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  gcongr
  nlinarith

#print axioms frame_bound
#print axioms some_relation
#print axioms small_minors
end DirectionSeven.Frame
