import Septic.CurveIndexSurfaceStep
import Septic.NinetySeptic

/-! Записка 04. §7. Степень 24 с сохранением A₇ и доминантностью на S* для общей септики. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Ninety IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

theorem septic_surface [Algebra ℚ k] (hk : ℵ₀ ≤ Algebra.trdeg ℚ k)
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    ∃ α : A7 ≃* (L ≃ₐ[K] L), PermutesSeven α (labelIn K x) ∧ SurfaceStep k α := by
  intro K L
  obtain ⟨_,_,α,hα⟩ := septic_group hi hx ht
  have hf := finite_stage_fg L (oriented_fg k a b c x)
  let q (i : Fin 3) : K := ⟨![a,b,c] i,coeff_le_oriented k a b c x
    (subset_adjoin k _ (Set.mem_range_self i))⟩
  have hq : AlgebraicIndependent k q := AlgebraicIndependent.of_comp K.val hi
  have hj : Function.Injective (labelIn K x) := fun _ _ h => hx.inj (congrArg Subtype.val h)
  exact ⟨α,hα,surface_step α hk hf hj hq hα⟩

theorem complex_surface [Algebra ℂ Ω] (hi : AlgebraicIndependent ℂ ![a,b,c])
    (hx : RootLabels a b c x) (ht : Algebra.trdeg ℂ Ω = 3) :
    let K := orientedBase ℂ a b c x
    let L := septicField ℂ a b c x
    ∃ α : A7 ≃* (L ≃ₐ[K] L), PermutesSeven α (labelIn K x) ∧ SurfaceStep ℂ α :=
  septic_surface enough_complex_constants hi hx ht

end Septic.CurveIndex
