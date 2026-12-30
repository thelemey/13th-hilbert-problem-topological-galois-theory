import Septic.CurveIndexPencilCurves
import Septic.NinetyLabelGeneration

/-! Записка 04. §7. Переход к расширенным константам для обоих пучков. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Ninety
open scoped Classical IntermediateField WithZero TensorProduct
variable {k M P K T : Type} [Field k] [Field M] [Field P] [Field K] [Field T]
    [Algebra k M] [Algebra k K]
variable {N : Type} [Field N] [Algebra k N] [Algebra K N]
    [IsScalarTower k K N]
    {j : ℕ} {s : M} {z : Label → M}

theorem ordered_image {R S : Type} [Field R] [Field S] (i : R →+* S)
    {t : R} {x : Label → R} (h : sevenPolynomial x = pencil j t) :
    sevenPolynomial (i ∘ x) = pencil j (i t) := by
  have he : orderedPoly x = pencil j t := h
  change orderedPoly (i ∘ x) = _
  rw [← ordered_map,he,pencil_map]

theorem lift_image {R S : Type} [Field R] [Field S] (i : R →+* S)
    (j : ℕ) (x : Label → R) :
    i ∘ lifted j x = lifted j (i ∘ x) := by
  funext l
  unfold lifted liftMark
  simp only [Function.comp_apply]
  split <;> simp only [map_div₀,map_pow,map_add,map_one]


theorem PencilModel.extend_constants [IsAlgClosed K] (m : PencilModel k j s z)
    (i : M →ₐ[k] N) (hi : Function.Injective (tensorEval K i)) (hg : adjoin K (Set.range i) = ⊤) :
    PencilModel K j (i s) (i ∘ z) :=
  ⟨m.shape,parameter_independent hi m.trans,ordered_image i.toRingHom m.roots,
    labels_generate i m.gen hg⟩

end Septic.CurveIndex
