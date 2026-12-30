import Septic.MotionsSelectRatios

/-! Записка 61. §6. Достаточное условие Бертини в терминах размерности образа. -/
namespace Septic.Motions
open IntermediateField Cardinal
open scoped Classical IntermediateField.algebraAdjoinAdjoin TensorProduct
variable {F E M I J : Type} [Field F] [Field E] [Field M] [Algebra F E]
    [Algebra E M] [Algebra F M] [IsScalarTower F E M]
    {A : I × J → M} {p q : J} {v : J → E}

variable [Fintype I] [Fintype J]

theorem Through.domain_of_rank [IsDomain (E ⊗[F] E)] (h : Through A v) (hp : v p ≠ 0)
    (hi : #I + 1 ≤ Algebra.trdeg F (adjoin F (Set.range (fun j => v j / v p))))
    (ha : AlgebraicIndependent E (offColumn A p))
    (hm : adjoin E (Set.range (offColumn A p)) = ⊤) :
    IsDomain (M ⊗[adjoin F (Set.range A)] M) := by
  obtain ⟨q,hq,s,hs⟩ := select_ratios (I:=I) hp (F:=F) (by simpa using hi)
  exact h.domain hp hq hs ha hm

theorem Through.bertini_of_rank [IsDomain (E ⊗[F] E)] (h : Through A v) (hp : v p ≠ 0)
    (hi : #I + 1 ≤ Algebra.trdeg F (adjoin F (Set.range (fun j => v j / v p))))
    (ha : AlgebraicIndependent E (offColumn A p))
    (hm : adjoin E (Set.range (offColumn A p)) = ⊤) :
    algebraicClosure (adjoin F (Set.range A)) M = ⊥ := by
  letI := h.domain_of_rank hp hi ha hm
  exact closed_of_tensor_domain

end Septic.Motions
