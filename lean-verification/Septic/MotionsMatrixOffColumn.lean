import Septic.MotionsMatrixBlocks

/-! Записка 61. §6. После удаления разрешённого столбца остаются в точности свободные параметры. -/
namespace Septic.Motions
open Finset IntermediateField
open scoped Classical IntermediateField TensorProduct
variable {F E M I J : Type} [Field F] [Field E] [Field M] [Algebra F E]
    [Algebra E M] [Algebra F M] [IsScalarTower F E M] [Fintype I] [Fintype J]
    {A : I × J → M} {p q : J} {v : J → E}

def offColumn (A : I × J → M) (p : J) (l : I × {j : J // j ≠ p}) := A (l.1,l.2.val)

omit [Fintype I] [Fintype J] [Field M] in
theorem off_range (A : I × J → M) (hpq : q ≠ p) :
    Set.range (otherBlock A p q) ∪ Set.range (slopeBlock A q) = Set.range (offColumn A p) := by
  ext x
  constructor
  · rintro (⟨⟨i,l⟩,rfl⟩|⟨i,rfl⟩)
    · exact ⟨(i,⟨l.val,l.property.1⟩),rfl⟩
    exact ⟨(i,⟨q,hpq⟩),rfl⟩
  rintro ⟨⟨i,l⟩,rfl⟩
  by_cases he : l.val = q
  · exact Or.inr ⟨i,by simp [offColumn,slopeBlock,he]⟩
  exact Or.inl ⟨(i,⟨l.val,l.property,he⟩),rfl⟩

omit [Fintype I] [Fintype J] in
theorem off_independent (hpq : q ≠ p) (h : AlgebraicIndependent E (offColumn A p)) :
    AlgebraicIndependent E (Sum.elim (slopeBlock A q) (otherBlock A p q)) := by
  let f : I ⊕ (I × other p q) → I × {j : J // j ≠ p} :=
    Sum.elim (fun i => (i,⟨q,hpq⟩)) fun l => (l.1,⟨l.2.val,l.2.property.1⟩)
  have he : Function.Injective f := by
    rintro (i|⟨i,l⟩) (j|⟨j,m⟩) <;> simp [f]
    · exact fun _ hh => (m.property.2 hh.symm).elim
    · exact fun _ hh => (l.property.2 hh).elim
    exact fun h1 h2 => ⟨h1,Subtype.ext h2⟩
  have hh : offColumn A p ∘ f = Sum.elim (slopeBlock A q) (otherBlock A p q) := by
    funext l;cases l <;> rfl
  rw [← hh]
  exact h.comp f he

omit [Fintype I] [Algebra F E] [IsScalarTower F E M] in
theorem Through.field (h : Through A v) (hp : v p ≠ 0) (hpq : q ≠ p) :
    adjoin F (Set.range (otherBlock A p q) ∪
      Set.range (cutParameters (slopeBlock A q) (rowFunctions (otherBlock A p q)
        (remaining v p q)) (algebraMap E M (v q/v p)))) =
      adjoin F (Set.range A) := by
  let L := adjoin F (Set.range A)
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ (⟨⟨i,l⟩,rfl⟩|⟨(i|i),rfl⟩)
    · exact subset_adjoin F _ (Set.mem_range_self (i,l.val))
    · exact subset_adjoin F _ (Set.mem_range_self (i,q))
    rw [cutParameters,Sum.elim_inr,h.intercepts hp hpq]
    exact L.neg_mem (subset_adjoin F _ (Set.mem_range_self _))
  apply adjoin_le_iff.mpr
  rintro _ ⟨⟨i,l⟩,rfl⟩
  by_cases hl : l = p
  · subst l
    apply neg_mem_iff.mp
    exact subset_adjoin _ _ (Or.inr ⟨Sum.inr i,h.intercepts hp hpq i⟩)
  by_cases hl' : l = q
  · subst l
    exact subset_adjoin _ _ (Or.inr (Set.mem_range_self (Sum.inl i)))
  exact subset_adjoin _ _ (Or.inl ⟨(i,⟨l,hl,hl'⟩),rfl⟩)

end Septic.Motions
