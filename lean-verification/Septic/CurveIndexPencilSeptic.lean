import Septic.CurveIndexPencilStep
import Septic.NinetySeptic

/-! Записка 04. §7. Достижение 120 для C* и 144 для второго пересечения на общей септике. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Ninety IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

theorem septic_pencils [Algebra ℚ k] (hk : ℵ₀ ≤ Algebra.trdeg ℚ k)
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    ∃ α : A7 ≃* (L ≃ₐ[K] L), PermutesSeven α (labelIn K x) ∧ PencilStep k 1 α ∧ PencilStep k 2 α := by
  intro K L
  obtain ⟨_,_,α,hα⟩ := septic_group hi hx ht
  have hf := finite_stage_fg L (oriented_fg k a b c x)
  exact ⟨α,hα,pencil_step α hk hf (.inl rfl),pencil_step α hk hf (.inr rfl)⟩

theorem complex_pencils [Algebra ℂ Ω] (hi : AlgebraicIndependent ℂ ![a,b,c])
    (hx : RootLabels a b c x) (ht : Algebra.trdeg ℂ Ω = 3) :
    let K := orientedBase ℂ a b c x
    let L := septicField ℂ a b c x
    ∃ α : A7 ≃* (L ≃ₐ[K] L), PermutesSeven α (labelIn K x) ∧ PencilStep ℂ 1 α ∧ PencilStep ℂ 2 α :=
  septic_pencils enough_complex_constants hi hx ht

end Septic.CurveIndex
