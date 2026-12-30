import Septic.QuarticMotionSetting
import Septic.QuarticMotionDegreeIdentity

/-! Записка 62. §8. Применение условия E ∩ L = K к трём коэффициентам. -/
namespace Septic.QuarticMotion
open IntermediateField Module Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {E : IntermediateField k M}
    {a b z u v w : M} {x : Label → M}

theorem Setting.coefficient_degree (s : Setting E a b z x)
    (hu : u ∈ E) (hv : v ∈ E) (hw : w ∈ E) :
    let K := orientedBase k a b z x
    let L := septicField k a b z x
    let T := Set.range ![u,v,w]
    FiniteDimensional L (adjoin L T) ∧ finrank L (adjoin L T) = finrank K (adjoin K T) := by
  intro K L T
  have he : adjoin K T ≤ extendScalars s.base := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hu
    · exact hv
    exact hw
  letI := s.finite
  letI : FiniteDimensional K (adjoin K T) :=
    FiniteDimensional.of_injective (inclusion he).toLinearMap (inclusion he).injective
  letI := s.galois
  obtain ⟨ρ,_⟩ := s.group
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite K L
  apply degree_identity
  exact eq_bot_iff.mpr ((inf_le_inf he le_rfl).trans (stage_inter L s.base s.disjoint).le)

end Septic.QuarticMotion
