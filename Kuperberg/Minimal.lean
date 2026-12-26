import Kuperberg.Frame
namespace DirectionSeven.Minimal
open Finset Polynomial Tail DirectionSeven.Frame Recurrence
open scoped Classical

variable {b : ℕ → ℤ} {r N : ℕ}

def Rel (b : ℕ → ℤ) (c : Fin r × Fin N → ℤ) :=
  ∀ n : ℤ, ∑ k, c k * entry b k n = 0

theorem clear (h : ¬ Free b r N) : ∃ c : Fin r × Fin N → ℤ, Rel b c ∧ ∃ i, c i ≠ 0 := by
  rw [Free,Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨v,hv,i,hvi⟩ := h
  let d : ℕ := ∏ k, (v k).den
  have hd : d ≠ 0 := prod_ne_zero_iff.mpr (fun k _ => (v k).den_pos.ne')
  have hmul (k) : ∃ z : ℤ, (z:ℚ) = d * v k := by
    obtain ⟨m,hm⟩ : (v k).den ∣ d := dvd_prod_of_mem (fun t => (v t).den) (mem_univ k)
    refine ⟨(v k).num * m, ?_⟩
    have hq := (div_eq_iff (by exact_mod_cast (v k).den_pos.ne' : ((v k).den:ℚ) ≠ 0)).mp
      (Rat.num_div_den (v k))
    rw [hm,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,hq]
    ring
  choose c hc using hmul
  refine ⟨c,fun n => ?_,i,?_⟩
  · have he := congrFun hv n
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_sum, Int.cast_mul, hc, mul_assoc, ← mul_sum, he, mul_zero, Int.cast_zero]
  · intro hi
    have := hc i
    rw [hi,Int.cast_zero] at this
    exact mul_ne_zero (by exact_mod_cast hd : (d:ℚ) ≠ 0) hvi this.symm

theorem free_rel (h : Free b r N) {c : Fin r × Fin N → ℤ} (e : Rel b c) :
    ∀ i, c i = 0 := by
  have h' := Fintype.linearIndependent_iff.mp h (fun i => (c i:ℚ))
  have hz : ∀ i, (c i:ℚ) = 0 := by
    apply h'
    funext n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact_mod_cast e n
  exact fun i => by exact_mod_cast hz i

theorem one_free (hb : b ≠ 0) (N : ℕ) : Free b 1 N := by
  have ex : ∃ n, b n ≠ 0 := Function.ne_iff.mp hb
  let m := Nat.find ex
  have hm : b m ≠ 0 := Nat.find_spec ex
  by_contra h
  obtain ⟨c,he,i,hi⟩ := clear h
  let T := univ.filter (fun j : Fin N => c (0,j) ≠ 0)
  have ht : T.Nonempty := ⟨i.2,mem_filter.mpr ⟨mem_univ _,by simpa [Subsingleton.elim i.1 0]
    using (show c (i.1,i.2) ≠ 0 from hi)⟩⟩
  let j := T.max' ht
  have hj := (mem_filter.mp (T.max'_mem ht)).2
  have hv := he (m - (j.val:ℤ))
  rw [Fintype.sum_prod_type, Fintype.sum_unique] at hv
  change ∑ k, c (0,k)*entry b (0,k) ((m:ℤ)-j.val) = 0 at hv
  rw [sum_eq_single_of_mem j (mem_univ _)] at hv
  · apply mul_ne_zero hj hm
    simpa [entry,weighted] using hv
  · intro k _ hkj
    by_cases h0 : c (0,k) = 0
    · rw [h0,zero_mul]
    have hlt : k < j := lt_of_le_of_ne (T.le_max' _ (mem_filter.mpr ⟨mem_univ _,h0⟩)) hkj
    unfold entry weighted
    simp only
    split
    · rw [not_not.mp (Nat.find_min ex (by change _ < m; omega)),mul_zero,mul_zero]
    · simp

theorem zero_free (b : ℕ → ℤ) (N : ℕ) : Free b 0 N :=
  linearIndependent_empty_type

theorem pick (hf : FrameBound b) (hb : b ≠ 0) :
    ∃ r M : ℕ, 0 < r ∧ (∀ N, Free b r N) ∧
    (∀ N ≤ M, Free b (r+1) N) ∧ ¬ Free b (r+1) (M+1) := by
  obtain ⟨d,N,hN⟩ := some_relation hf
  have ee : ∃ i, ∃ j, ¬ Free b i j := ⟨d,N,hN⟩
  have he := Nat.find_spec ee
  generalize hd : Nat.find ee = i at he
  cases i with
  | zero =>
    obtain ⟨j,hj⟩ := he
    exact (hj (zero_free _ _)).elim
  | succ r =>
    have hmin : ∀ N, Free b r N := by
      intro m
      by_contra h
      exact Nat.find_min ee (show r < Nat.find ee by omega) ⟨m,h⟩
    have hr : 0 < r := by
      by_contra! h
      have := Nat.eq_zero_of_le_zero h
      subst r
      obtain ⟨j,hj⟩ := he
      exact hj (one_free hb j)
    have hx := Nat.find_spec he
    generalize hm : Nat.find he = m at hx
    cases m with
    | zero => exact (hx linearIndependent_empty_type).elim
    | succ M =>
      refine ⟨r,M,hr,hmin,fun j hj => ?_,hx⟩
      exact not_not.mp (Nat.find_min he (show j < Nat.find he by omega))


theorem top_nonzero {c : Fin (r+1) × Fin N → ℤ}
    (hf : Free b r N) (he : Rel b c) (hn : ∃ i, c i ≠ 0) :
    ∃ j, c (Fin.last r, j) ≠ 0 := by
  by_contra! hz
  let v : Fin r × Fin N → ℤ := fun i => c (i.1.castSucc,i.2)
  have hv : Rel b v := by
    intro n
    have e := he n
    rw [Fintype.sum_prod_type,Fin.sum_univ_castSucc] at e
    simp only [hz, zero_mul, sum_const_zero, add_zero] at e
    rw [Fintype.sum_prod_type]
    exact e
  obtain ⟨⟨i,j⟩,hi⟩ := hn
  apply hi
  refine Fin.lastCases ?_ ?_ i
  · exact hz j
  · exact fun k => free_rel hf hv (k,j)

theorem zero_nonzero {c : Fin r × Fin (N+1) → ℤ}
    (hf : Free b r N) (he : Rel b c) (hn : ∃ i, c i ≠ 0) :
    ∃ k, c (k,0) ≠ 0 := by
  by_contra! hz
  let v : Fin r × Fin N → ℤ := fun i => c (i.1,i.2.succ)
  have hv : Rel b v := by
    intro n
    have e := he (n-1)
    rw [Fintype.sum_prod_type] at e
    simp only [Fin.sum_univ_succ, hz, zero_mul, zero_add] at e
    rw [Fintype.sum_prod_type]
    simpa only [v, entry, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      show ∀ k : ℤ, n-1+(k+1)=n+k by intro; ring] using e
  obtain ⟨⟨i,j⟩,hi⟩ := hn
  apply hi
  refine Fin.cases ?_ ?_ j
  · exact hz i
  · exact fun k => free_rel hf hv (i,k)

noncomputable def make {s : ℕ} (v : Fin s → ℤ) : ℤ[X] :=
  ∑ i, C (v i) * X^i.val

theorem coeff_make {s : ℕ} (v : Fin s → ℤ) (i : Fin s) :
    (make v).coeff i.val = v i := by
  simp [make, coeff_X_pow, Fin.val_inj]

theorem degree_make (v : Fin (r+1) → ℤ) : (make v).natDegree ≤ r := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem data (hf : FrameBound b) (hb : b ≠ 0) :
    ∃ r M, Nonempty (Data b r M) ∧ ∀ n, Free b r n := by
  obtain ⟨r,M,hr,hind,hM,hno⟩ := pick hf hb
  obtain ⟨c,he,hn⟩ := clear hno
  let R : ℕ → ℤ[X] := fun n => if h : n < M+1 then
    make (fun k => c (k,⟨n,h⟩)) else 0
  let Q := make (fun j : Fin (M+1) => c (Fin.last r,j))
  have hQ : Q ≠ 0 := by
    obtain ⟨i,hi⟩ := top_nonzero (hind _) he hn
    intro h
    apply hi
    have := coeff_make (fun j : Fin (M+1) => c (Fin.last r,j)) i
    change Q.coeff _ = _ at this
    rw [h,coeff_zero] at this
    exact this.symm
  have hH : R 0 ≠ 0 := by
    obtain ⟨i,hi⟩ := zero_nonzero (hM M le_rfl) he hn
    intro h
    have h0 : make (fun k => c (k,0)) = 0 := by simpa [R] using h
    have := coeff_make (fun k => c (k,0)) i
    rw [h0, coeff_zero] at this
    exact hi this.symm
  refine ⟨r,M,⟨⟨Q,R,hr,hQ,hH,?_,?_,?_,?_⟩⟩,hind⟩
  · intro i
    unfold R
    split
    next h =>
      exact (coeff_make (fun j : Fin (M+1) => c (Fin.last r,j)) ⟨i,h⟩).trans
        (coeff_make (fun k => c (k,⟨i,h⟩)) (Fin.last r)).symm
    next h =>
      rw [coeff_zero,coeff_eq_zero_of_natDegree_lt
        ((degree_make _).trans_lt (show M < i by omega))]
  · intro i
    unfold R
    split
    · exact degree_make _
    · simp
  · intro i hi
    exact dite_eq_right (by omega : ¬ i < M+1)
  · intro n
    have e := he n
    rw [Fintype.sum_prod_type,Finset.sum_comm] at e
    rw [← Fin.sum_univ_eq_sum_range]
    refine Eq.trans (sum_congr rfl ?_) e
    intro i _
    simp only [R,dite_eq_left i.isLt,make,weighted,eval_finsetSum,
      eval_mul,eval_C,eval_pow,eval_X,sum_mul,entry,mul_assoc]


#print axioms data
#print axioms pick
end DirectionSeven.Minimal
