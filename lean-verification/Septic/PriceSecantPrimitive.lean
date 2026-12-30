import Septic.PriceNoMiddle
import Septic.PriceSecantPair
import Septic.PriceSecantEmbedding
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Записка 58. §8. Примитивность поля общего сечения при бирациональном отображении кривой. -/
namespace Septic.Price
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k U M Ω I : Type} [Field k] [Field U] [Field M] [Field Ω] [Algebra k U]
    [Algebra k M] [Algebra U M] [IsScalarTower k U M] [Algebra k Ω] [Algebra M Ω]
    [Algebra U Ω] [IsScalarTower k M Ω] [IsScalarTower U M Ω] [IsScalarTower k U Ω]
    [Fintype I] {t : I → M} {f : I → U} {q : I} {P : IntermediateField k M}

set_option maxHeartbeats 600000 in
theorem generic_off_diagonal [IsAlgClosed k]
    (hi : AlgebraicIndependent U t) (hm : adjoin U (Set.range t) = ⊤)
    (hu : Algebra.IsAlgebraic k⟮f q⟯ U) (hg : adjoin k (Set.range f) = ⊤)
    (ht : ∀ i, t i ∈ P) (hs : incidenceValue t f ∈ P) :
    OffDiagonal (IsScalarTower.toAlgHom P M Ω) := by
  intro φ ψ hφ hψ z hz
  have ha : AlgebraicIndependent U (algebraMap M Ω ∘ t) :=
    hi.map' (f:=IsScalarTower.toAlgHom U M Ω) (algebraMap M Ω).injective
  obtain ⟨F,hF,l,r,hb,hc,hd⟩ := (secant_embedding ht hs φ).pair
    (secant_embedding ht hs ψ) ha hu
    (secant_distinct ht hm hg hφ) (secant_distinct ht hm hg hψ)
  have he (a : U) : Coupled l r (algebraMap M Ω (algebraMap U M a))
      (algebraMap M Ω (algebraMap U M a)) := by
    rw [← IsScalarTower.algebraMap_apply U M Ω]
    exact hb a
  have hd' (i : I) : Coupled l r (φ (t i)) (ψ (t i)) := by
    rw [fixes_base φ _ (ht i),fixes_base ψ _ (ht i)]
    exact hd i
  have hh : Coupled l r (φ z) (ψ z) :=
    Coupled.generated (φ:=φ.toRingHom) (ψ:=ψ.toRingHom) hm hc hd' z
  rw [hz] at hh
  exact hh.eq (Coupled.generated (φ:=algebraMap M Ω) (ψ:=algebraMap M Ω) hm he hd z)

theorem generic_primitive [IsAlgClosed k] [CharZero M] [FiniteDimensional P M]
    (hi : AlgebraicIndependent U t) (hm : adjoin U (Set.range t) = ⊤)
    (hu : Algebra.IsAlgebraic k⟮f q⟯ U) (hg : adjoin k (Set.range f) = ⊤)
    (ht : ∀ i, t i ∈ P) (hs : incidenceValue t f ∈ P) : NoMiddle P M :=
  (generic_off_diagonal (Ω:=AlgebraicClosure M) hi hm hu hg ht hs).no_middle

end Septic.Price
