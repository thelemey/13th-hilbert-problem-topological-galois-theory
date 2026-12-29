import Septic.NinetyTensorFull
import Septic.PureIntersection

/-! Записка 52. Сохранение степени при чисто трансцендентной замене базы и после переноса общих параметров в константы. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical TensorProduct IntermediateField

variable {D A U K B N : Type} [Field D] [Field A] [Field U] [Field K] [Field B] [Field N]

theorem regular_swap [CharZero D] [Algebra D U] [Algebra D K] [Algebra.IsAlgebraic D K]
    (hc : algebraicClosure D U = ⊥) : IsField (K ⊗[D] U) :=
  field_of_onto (regular_tensor_field hc K)
    (Algebra.TensorProduct.comm D U K).toRingEquiv.toRingHom
    (Algebra.TensorProduct.comm D U K).surjective

theorem section_degree [CharZero D] [Algebra D K] [Algebra.IsAlgebraic D K]
    [Algebra D A] [Algebra A U] [Algebra D U] [IsScalarTower D A U]
    [Algebra A B] [Algebra D B] [IsScalarTower D A B]
    [Algebra A N] [Algebra B N] [IsScalarTower A B N]
    (hc : algebraicClosure D U = ⊥)
    (f : K →ₐ[D] B) (g : U →ₐ[A] N) (hg : adjoin B (Set.range g) = ⊤)
    (hf : adjoin A (Set.range f) = ⊤) :
    finrank B N = finrank A U :=
  tower_degree_exact (regular_swap hc) f g hg hf

theorem rational_degree [CharZero A] [Algebra A U] [Algebra.IsAlgebraic A U]
    [Algebra A N] {x : N} (hx : Transcendental A x)
    (g : U →ₐ[A] N) (hg : adjoin A⟮x⟯ (Set.range g) = ⊤) :
    finrank A⟮x⟯ N = finrank A U :=
  tensor_full g hg (regular_tensor_field (Descent.simple_constants hx) U)

end Septic.Ninety
