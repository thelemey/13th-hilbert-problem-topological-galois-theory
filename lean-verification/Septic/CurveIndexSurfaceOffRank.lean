import Septic.CurveIndexSurfaceOver
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Записка 04. §7. Матрица и поле точки после исключения столбца. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions
open scoped Classical IntermediateField TensorProduct
variable {k M I J U : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A B : I × J → M} {z w : U → M} {H : J → MvPolynomial U k} {j : J}

omit [Fintype I] [Fintype J] in
theorem column_card (I : Type) (j : J) : #I + #(I × {l : J // l ≠ j}) ≤ #(I × J) := by
  let f : I ⊕ (I × {l : J // l ≠ j}) → I × J :=
    Sum.elim (fun i => (i,j)) (fun l => (l.1,l.2.val))
  have he : Function.Injective f := by
    rintro (i|⟨i,l⟩) (u|⟨u,q⟩) <;> simp [f]
    · exact fun _ hh => (q.property hh.symm).elim
    · exact fun _ hh => (l.property hh).elim
    exact fun h₁ h₂ => ⟨h₁,Subtype.ext h₂⟩
  simpa only [mk_sum,lift_id] using mk_le_of_injective he

omit [Fintype I] in
theorem Meets.matrix_mem (h : Meets H A z) (hj : aeval z (H j) ≠ 0) (p : I × J) :
    A p ∈ adjoin (adjoin k (Set.range z)) (Set.range (offColumn A j)) := by
  let E := adjoin k (Set.range z)
  let T := adjoin E (Set.range (offColumn A j))
  exact h.in_field (D:=T.restrictScalars k) hj
    (fun q => subset_adjoin E (Set.range (offColumn A j)) (Set.mem_range_self q))
    (fun i => T.algebraMap_mem (⟨_,subset_adjoin k _ (Set.mem_range_self i)⟩ : E)) p

omit [Fintype I] in
theorem Meets.free_generate (h : Meets H A z) (hj : aeval z (H j) ≠ 0)
    (hg : adjoin k (Set.range A ∪ Set.range z) = ⊤) :
    adjoin (adjoin k (Set.range z)) (Set.range (offColumn A j)) = ⊤ := by
  let E := adjoin k (Set.range z)
  let T := adjoin E (Set.range (offColumn A j))
  have hh : adjoin k (Set.range A ∪ Set.range z) ≤ T.restrictScalars k := by
    apply adjoin_le_iff.mpr
    rintro _ (⟨p,rfl⟩|⟨i,rfl⟩)
    · exact h.matrix_mem hj p
    exact T.algebraMap_mem (⟨_,subset_adjoin k _ (Set.mem_range_self i)⟩ : E)
  rw [hg] at hh
  exact eq_top_iff.mpr fun x _ => hh (show x ∈ (⊤ : IntermediateField k M) from trivial)

end Septic.CurveIndex
