import Septic.NinetyCompression
import Septic.NinetySeptic

/-! Записка 52. Верхняя граница в исходном надполе и точное место применения нижней границы из записки 04. -/
namespace Septic.Ninety
open IntermediateField Module Descent
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k]
    [Field Ω]  [Algebra k Ω]
    {K : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x : Label → Ω} {a b c : Ω}

def curveDegrees (L : IntermediateField K Ω) : Set ℕ :=
  {n | ∃ E D : IntermediateField k Ω, Compression L E D ∧ extensionDegree K E = n}

theorem Attained.member (h : Attained L x) : 90 ∈ curveDegrees L := by
  obtain ⟨E,w,_,_,hc,hd,_⟩ := h
  exact ⟨E,labelField k w,hc,hd⟩

theorem Attained.minimum (h : Attained L x)
    (lower : ∀ E D, Compression L E D → 90 ≤ extensionDegree K E) :
    IsLeast (curveDegrees L) 90 := by
  refine ⟨h.member,?_⟩
  rintro _ ⟨E,D,hc,rfl⟩
  exact lower E D hc

variable [CharZero k] [IsAlgClosed k] [IsAlgClosed Ω] [CharZero Ω]

theorem septic_attained [Algebra ℚ k] (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k)
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) : Attained (septicField k a b c x) x := by
  obtain ⟨_,_,α,hα⟩ := septic_group hi hx ht
  have hs := step α hk (finite_stage_fg (septicField k a b c x) (oriented_fg k a b c x))
  exact hs.compression (X:=labelIn (orientedBase k a b c x) x) hα (fun _ => rfl) hx.inj

theorem complex_attained [Algebra ℂ Ω] (hi : AlgebraicIndependent ℂ ![a,b,c])
    (hx : RootLabels a b c x) (ht : Algebra.trdeg ℂ Ω = 3) :
    Attained (septicField ℂ a b c x) x :=
  septic_attained enough_complex_constants hi hx ht

end Septic.Ninety
