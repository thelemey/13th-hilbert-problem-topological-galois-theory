import Septic.NinetyTwoConstants
import Septic.NinetyFiniteSupport

/-! Записка 52. Удаление двух независимых констант с сохранением конечного списка образующих. -/
namespace Septic.Ninety
open IntermediateField
open scoped Classical Cardinal
variable {k P : Type} [Field k] [Field P] [Algebra ℚ k] [Algebra ℚ P] [Algebra k P]
    [IsScalarTower ℚ k P] {ι ν : Type} {v : ι → k} {y : ν → P}

theorem combined_basis [Infinite ι] (hv : IsTranscendenceBasis ℚ v)
    (hy : IsTranscendenceBasis k y) {S : Set P} (hs : S.Finite) :
    ∃ (e : Fin 2 ↪ ι) (D : IntermediateField ℚ P),
      AlgebraicIndependent D (algebraMap k P ∘ v ∘ e) ∧
      (∀ a ∈ S, IsAlgebraic D a) ∧
      ∀ a ∈ v '' (Set.range e)ᶜ, algebraMap k P a ∈ D := by
  let w := Sum.elim y (algebraMap k P ∘ v)
  have hw : IsTranscendenceBasis ℚ w := hv.sumElim_comp hy
  letI : Algebra.IsAlgebraic (adjoin ℚ (Set.range w)) P := hw.isAlgebraic_field
  obtain ⟨t,ht,htw,hta⟩ := finite_support hs (fun a _ =>
    Algebra.IsAlgebraic.isAlgebraic (R:=adjoin ℚ (Set.range w)) a)
  obtain ⟨e,he⟩ := avoid_finite ((algebraMap k P).injective.comp hv.1.injective) ht
  let j : Fin 2 ↪ ν ⊕ ι := ⟨Sum.inr ∘ e,Sum.inr_injective.comp e.injective⟩
  let D := adjoin ℚ (w '' (Set.range j)ᶜ)
  have htD : t ⊆ D := by
    intro a ha
    obtain ⟨i,rfl⟩ := htw ha
    apply subset_adjoin ℚ _
    apply Set.mem_image_of_mem
    rintro ⟨n,rfl⟩
    exact he n ha
  refine ⟨e,D,independent_complement hw.1 j,?_,?_⟩
  · intro a ha
    exact algebraic_adjoin_of (fun z => algebraic_mem_of (D.algebraMap_mem z))
      (fun z hz => algebraic_mem_of (htD hz)) (hta a ha)
  · rintro _ ⟨i,hi,rfl⟩
    refine subset_adjoin ℚ _ ⟨Sum.inr i,?_,rfl⟩
    rintro ⟨n,h⟩
    exact hi ⟨n,Sum.inr.inj h⟩

end Septic.Ninety
