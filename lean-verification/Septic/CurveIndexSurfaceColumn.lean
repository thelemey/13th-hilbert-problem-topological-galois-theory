import Septic.CurveIndexSurfaceIncidence

/-! Записка 04. §7. Независимость исключаемого столбца и нижняя оценка размерности точки. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions
open scoped Classical IntermediateField TensorProduct
variable {k M I J U : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A B : I × J → M} {z w : U → M} {H : J → MvPolynomial U k} {j : J}

omit [Fintype I] [Fintype J] in
theorem column_independent (hi : AlgebraicIndependent k A) (j : J) :
    AlgebraicIndependent (adjoin k (Set.range (offColumn A j))) (slopeBlock A j) := by
  let f : I ⊕ (I × {l : J // l ≠ j}) → I × J :=
    Sum.elim (fun i => (i,j)) (fun l => (l.1,l.2.val))
  have he : Function.Injective f := by
    rintro (i|⟨i,l⟩) (u|⟨u,q⟩) <;> simp [f]
    · exact fun _ hh => (q.property hh.symm).elim
    · exact fun _ hh => (l.property hh).elim
    exact fun h₁ h₂ => ⟨h₁,Subtype.ext h₂⟩
  have hh : A ∘ f = Sum.elim (slopeBlock A j) (offColumn A j) := by
    funext l
    cases l <;> rfl
  have hu := hi.comp f he
  rw [hh] at hu
  exact algebraicIndependent_adjoin_iff.mpr (AlgebraicIndependent.sumElim_iff.mp hu).2

omit [Fintype I] in
theorem Meets.column_rank {D : IntermediateField k M}
    (h : Meets H A z) (hj : aeval z (H j) ≠ 0)
    (hd : ∀ p, offColumn A j p ∈ D) (hi : AlgebraicIndependent D (slopeBlock A j)) :
    #I ≤ Algebra.trdeg D (adjoin D (Set.range z)) := by
  let T := adjoin D (Set.range z)
  have he (p) : A p ∈ T := h.in_field (D:=T.restrictScalars k) hj
    (fun p => T.algebraMap_mem (⟨_,hd p⟩ : D))
    (fun i => subset_adjoin D _ (Set.mem_range_self i)) p
  let b (i : I) : T := ⟨A (i,j),he _⟩
  have hu : AlgebraicIndependent D b := AlgebraicIndependent.of_comp T.val hi
  exact hu.cardinalMk_le_trdeg

end Septic.CurveIndex
