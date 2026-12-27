import Septic.SectionDomain
import Septic.TensorRegular

/-! Записка 44, §9. Полевой вариант теоремы Бертини для общего
члена пучка f + t g. Над алгебраически замкнутым полем достаточно
независимости двух функций f и g. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F E M : Type} [Field F] [IsAlgClosed F] [Field E] [Field M]
    [Algebra F E] [Algebra E M] [Algebra F M] [IsScalarTower F E M]
    {t : M} {f g : E}

theorem bertini_pencil (hi : AlgebraicIndependent F ![f,g])
    (ht : Transcendental E t) (hm : E⟮t⟯ = ⊤) :
    algebraicClosure (sectionField F t f g) M = ⊥ := by
  letI := section_domain hi ht hm
  exact closed_of_tensor_domain

end Septic
