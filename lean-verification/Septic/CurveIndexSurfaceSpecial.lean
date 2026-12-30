import Septic.MotionsMatrixOffColumn

/-! Записка 04. §7. Восстановление независимости матрицы из независимости остальных столбцов. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Motions
open scoped Classical
variable {D E M I J : Type} [Field D] [Field E] [Field M] [Algebra D E]
    [Algebra E M] [Algebra D M] [IsScalarTower D E M] [Fintype I] [Fintype J]
    {A : I × J → M} {j : J} {v : J → E}

theorem independent_negative_rows {s : I → J}
    (hs : AlgebraicIndependent D (v ∘ s)) (ha : AlgebraicIndependent E A) :
    AlgebraicIndependent (adjoin D (Set.range A)) (fun i => -rowFunctions A v i) := by
  let c (p : I × J) := if p.2 = s p.1 then (-1:D) else 0
  let Y : I → MvPolynomial (I × J) E := fun i => -(∑ l, X (i,l)*C (v l))
  have he : (fun i => aeval (algebraMap D E ∘ c) (Y i)) = v ∘ s := by
    funext i
    simp [Y,c,apply_ite]
  have hu : AlgebraicIndependent D (fun i => aeval (algebraMap D E ∘ c) (Y i)) :=
    he.symm ▸ hs
  simpa only [Y,map_neg,map_sum,map_mul,aeval_X,aeval_C,rowFunctions] using independent_at Y c hu ha

omit [Algebra D E] [Algebra E M] [IsScalarTower D E M] [Fintype I] [Fintype J] in
theorem independent_rebuild (ha : AlgebraicIndependent D (offColumn A j))
    (hb : AlgebraicIndependent (adjoin D (Set.range (offColumn A j))) (slopeBlock A j)) :
    AlgebraicIndependent D A := by
  let f : I ⊕ (I × {l : J // l ≠ j}) → I × J :=
    Sum.elim (fun i => (i,j)) (fun l => (l.1,l.2.val))
  have hf : Function.Surjective f := by
    rintro ⟨i,l⟩
    by_cases h : l = j
    · subst l;exact ⟨.inl i,rfl⟩
    exact ⟨.inr (i,⟨l,h⟩),rfl⟩
  have he : A ∘ f = Sum.elim (slopeBlock A j) (offColumn A j) := by
    funext l
    cases l <;> rfl
  have hh := ha.sumElim (algebraicIndependent_adjoin_iff.mp hb)
  rw [← he] at hh
  obtain ⟨g,hg⟩ := hf.hasRightInverse
  have hg' : (A ∘ f) ∘ g = A := funext fun p => congrArg A (hg p)
  rw [← hg']
  exact hh.comp g hg.injective

theorem independent_through (h : Through A v) (hj : v j = 1)
    {s : I → {l : J // l ≠ j}} (hs : AlgebraicIndependent D (fun i => v (s i).val))
    (ha : AlgebraicIndependent E (offColumn A j)) : AlgebraicIndependent D A := by
  let u := fun l : {l : J // l ≠ j} => v l.val
  have he : slopeBlock A j = fun i => -rowFunctions (offColumn A j) u i := by
    funext i
    have hh := h i
    rw [← add_sum_erase _ _ (mem_univ j),hj,map_one,mul_one,
      sum_subtype _ (p:=fun l => l ≠ j) (by intro l;simp)] at hh
    exact eq_neg_of_add_eq_zero_left hh
  apply independent_rebuild (ha.restrictScalars (algebraMap D E).injective)
  rw [he]
  exact independent_negative_rows (s:=s) (v:=u) hs ha

end Septic.CurveIndex
