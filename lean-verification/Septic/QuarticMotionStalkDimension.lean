import Septic.QuarticMotionStalkConstants
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! Записка 62. §7. Размерность локального кольца интегральной схемы через поле функций. -/
namespace Septic.QuarticMotion
open AlgebraicGeometry CategoryTheory
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {Z : Scheme.{0}} {π : Z ⟶ Spec (.of k)}
open TopologicalSpace TopCat
variable [IsIntegral Z]

noncomputable def functionRank (π : Z ⟶ Spec (.of k)) :=
  letI := stalkScalars π (genericPoint Z)
  Algebra.trdeg k Z.functionField

theorem stalk_rank (π : Z ⟶ Spec (.of k)) (z : Z) :
    letI := stalkScalars π z
    Algebra.trdeg k (Z.presheaf.stalk z) ≤ functionRank π := by
  letI := stalkScalars π z
  letI := stalkScalars π (genericPoint Z)
  let f : Z.presheaf.stalk z ⟶ Z.functionField :=
    Z.presheaf.stalkSpecializes ((genericPoint_spec Z).specializes trivial)
  have he : localConstants π z ≫ f = localConstants π (genericPoint Z) := by
    unfold f localConstants
    rw [Category.assoc,Category.assoc,Z.presheaf.germ_stalkSpecializes]
  let g : (Z.presheaf.stalk z) →ₐ[k] Z.functionField :=
    ⟨f.hom,fun a => DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp he) a⟩
  have hi : Function.Injective g := IsFractionRing.injective (Z.presheaf.stalk z) Z.functionField
  exact trdeg_le_of_injective g hi

end Septic.QuarticMotion
