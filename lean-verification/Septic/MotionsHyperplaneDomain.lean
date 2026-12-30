import Septic.MotionsMatrixOffColumn
import Septic.MotionsJoinedBertini

/-! Записка 61. §6. Целостность над полем матрицы при независимости выделенных отношений. -/
namespace Septic.Motions
open Finset IntermediateField
open scoped Classical IntermediateField TensorProduct
variable {F E M I J : Type} [Field F] [Field E] [Field M] [Algebra F E]
    [Algebra E M] [Algebra F M] [IsScalarTower F E M] [Fintype I] [Fintype J]
    {A : I × J → M} {p q : J} {v : J → E}

theorem Through.domain [IsDomain (E ⊗[F] E)] (h : Through A v) (hp : v p ≠ 0) (hpq : q ≠ p)
    {s : I → other p q}
    (hi : AlgebraicIndependent F (joinCoordinates (remaining v p q ∘ s) (v q/v p)))
    (ha : AlgebraicIndependent E (offColumn A p))
    (hm : adjoin E (Set.range (offColumn A p)) = ⊤) :
    IsDomain (M ⊗[adjoin F (Set.range A)] M) := by
  have he : allParameters F (otherBlock A p q) (slopeBlock A q) (remaining v p q)
      (v q/v p) = adjoin F (Set.range A) := h.field hp hpq
  rw [← he]
  exact joined_domain hi (off_independent hpq ha) (by rwa [off_range A hpq])

theorem Through.bertini [IsDomain (E ⊗[F] E)] (h : Through A v) (hp : v p ≠ 0) (hpq : q ≠ p)
    {s : I → other p q}
    (hi : AlgebraicIndependent F (joinCoordinates (remaining v p q ∘ s) (v q/v p)))
    (ha : AlgebraicIndependent E (offColumn A p))
    (hm : adjoin E (Set.range (offColumn A p)) = ⊤) :
    algebraicClosure (adjoin F (Set.range A)) M = ⊥ := by
  letI := h.domain hp hpq hi ha hm
  exact closed_of_tensor_domain

end Septic.Motions
