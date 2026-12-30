import Septic.QuarticMotionComposite
import Septic.QuarticMotionDimension
import Septic.QuarticMotionRank

/-! Записка 62. §1. Исходная постановка в композите M = EL. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open IntermediateField
variable {K E : IntermediateField k M} {L : IntermediateField K M} {a b z u v : M}

structure Setting (E : IntermediateField k M) (a b z : M) (x : Label → M) : Prop where
  independent : AlgebraicIndependent k ![a,b,z]
  labels : RootLabels a b z x
  galois : IsGalois (orientedBase k a b z x) (septicField k a b z x)
  group : ∃ ρ : A7 ≃* (septicField k a b z x ≃ₐ[orientedBase k a b z x] septicField k a b z x),
    ∀ g i, ρ g (labelIn (orientedBase k a b z x) x i) =
      labelIn (orientedBase k a b z x) x (g • i)
  base : orientedBase k a b z x ≤ E
  finite : Module.Finite (orientedBase k a b z x) (extendScalars base)
  disjoint : E ⊓ (septicField k a b z x).restrictScalars k = orientedBase k a b z x
  composite : E ⊔ (septicField k a b z x).restrictScalars k = ⊤

theorem finite_element {F : Type} [Field F] [Algebra F M] {T : IntermediateField F M}
    (hT : Module.Finite F T) {t : M} (ht : t ∈ T) : IsAlgebraic F t := by
  letI := hT
  exact (algebraic_mem_of ht).isIntegral.trans_isAlgebraic F

namespace Setting
variable (s : Setting E a b z x)
include s

theorem realizes : Realizes E x := by
  letI := s.galois
  obtain ⟨ρ,hρ⟩ := s.group
  exact realize_composite ρ (labelIn (orientedBase k a b z x) x) hρ s.base s.disjoint s.composite

theorem family : Family k 7 3 (septic a b z) := by
  apply hamilton s.independent
  apply composite_dimension s.independent s.labels _ s.composite
  intro t ht
  exact finite_element (T:=extendScalars s.base) s.finite ht

theorem outputs (hu : u ∈ E) (hv : v ∈ E) (hw : w ∈ E) :
    Realizes k (values x (quartic u v w)) ∧ Function.Injective (values x (quartic u v w)) := by
  have hr := realize_outputs s.realizes hu hv hw
  exact ⟨hr,distinct_outputs hr s.labels.inj⟩

end Setting

end Septic.QuarticMotion
