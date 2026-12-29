import Septic.SurfaceFiber
import Septic.GeometricTest
import Septic.SepticZeroRank
import Septic.RadicalStage

/-! Записка 51. Теорема 2 на общей септике над произвольным конечным полным этапом. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [CharZero k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

set_option maxHeartbeats 850000 in
theorem septic_candidate_test (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      let U := E.restrictScalars k
      let M := stageField L U
      U ⊓ L.restrictScalars k = K →
      ∀ C : IntermediateField k U, Algebra.trdeg k C = 2 →
        algebraicClosure C M = ⊥ →
        GeometricTest k C Ω (stageValue L U ∘ labelIn K x) := by
  intro K L E _ U M hm C hd hr
  have hk : K ≤ U := base_le E
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  letI : IsGalois U M := stage_galois L hk
  let X := stageValue L U ∘ labelIn K x
  obtain ⟨π,hπ⟩ := stage_action ρ _ hρ hk hm
  letI := Finite.of_equiv A7 π.toEquiv
  letI : FiniteDimensional U M := IsGalois.finiteDimensional_of_finite U M
  have hf : (⊤ : IntermediateField k U).FG := finite_stage_fg E (oriented_fg k a b c x)
  have he : Algebra.trdeg k U = 3 := le_antisymm
    ((trdeg_le_of_injective U.val U.val.injective).trans ht.le)
    ((oriented_trdeg hi ht x).ge.trans (trdeg_le_of_injective (inclusion hk) (inclusion hk).injective))
  have hC : CurveField C M := surface_fiber hf he hd
  have hX : Moves C X := surface_moves C π hπ
  have hj : Function.Injective X := fun _ _ h => hx.inj (congrArg M.val h)
  have hh : Hamilton X := Hamilton.of_map M.val.toRingHom (septic_hamilton hx)
  have hp : ∏ i, X i = -1 := by
    apply M.val.injective
    rw [map_prod,map_neg,map_one]
    exact product_minus_one hx
  exact geometric_test k Ω hr hC hX hj hh hp

end Septic.Parameters
