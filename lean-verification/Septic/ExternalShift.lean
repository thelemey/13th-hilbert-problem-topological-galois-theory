import Septic.ExternalCoordinate
import Septic.CenteredOrbit
import Septic.ThreeShifts

/-! Записка 41, §4. Одна и та же семёрка даёт контрпример для
всех упорядоченных троек при заранее заданном сдвиге. -/
namespace Septic
open Module IntermediateField

variable {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra E M] [Algebra k M] [IsScalarTower k E M]
    (ρ : A7 ≃* (M ≃ₐ[E] M))

def ExternalCurve (k : Type) [Field k] [Algebra k M] (ρ : A7 ≃* (M ≃ₐ[E] M))
    (h : E) : Prop :=
  ∃ D : IntermediateField k M, Algebra.trdeg k D = 1 ∧
    (∀ g : A7, ∀ z ∈ D, ρ g z ∈ D) ∧ (∀ g : A7, (∀ z ∈ D, ρ g z = z) → g = 1) ∧
    Transcendental D (algebraMap E M h)

theorem PermutesSeven.scale {y : Label → M} (hy : PermutesSeven ρ y) (t : E) :
    PermutesSeven ρ (fun i => algebraMap E M t * y i) := by
  intro g i
  rw [map_mul,AlgEquiv.commutes,hy g i]

variable [CharZero k] [CharZero E] [CharZero M] [IsAlgClosed k]
    [IsGalois E M] [FiniteDimensional E M]

theorem external_shift {x : Label → M} (hρ : PermutesSeven ρ x) (hx : Function.Injective x)
    {b : Fin 3 → E} (hb : IsTranscendenceBasis k b) {h : E} (hc : ExternalCurve k ρ h) :
    ∃ y : Label → M, PermutesSeven ρ y ∧ Function.Injective y ∧ ∑ i, y i = 0 ∧
      ∀ u : Triple, wedge k (y ∘ u) = 0 ∧
        wedge k ((fun i => y i + algebraMap E M h) ∘ u) ≠ 0 := by
  obtain ⟨D,hd,hs,hf,he⟩ := hc
  obtain ⟨z,v,hz,ht,ho,hi,hv,hg⟩ := centered_orbit ρ hρ hx D hs hf
  have hn : v 0 ∉ (⊥ : IntermediateField k M) := by
    intro hm
    obtain ⟨a,ha⟩ := mem_bot.mp hm
    exact ho (mem_bot.mpr ⟨algebraMap k E a,(IsScalarTower.algebraMap_apply k E M a).symm.trans ha⟩)
  have hsum : ∑ i, v i = 0 := by
    rw [trace_seven ρ hg _ (degree_seven ρ hρ hx 0) hz.symm,ht,map_zero]
  have hb' := basis_upstairs (M := M) hb
  obtain ⟨i,hi',hw⟩ := choose_third hb' (pair_with_external (hv 0) hn he)
  let t := algebraMap E M (b i)
  have hr := PermutesSeven.scale ρ hg (b i)
  refine ⟨fun j => t * v j,hr,fun a b hab => hi (mul_left_cancel₀ hi' hab),?_,fun u => ?_⟩
  · rw [← Finset.mul_sum,hsum,mul_zero]
  · have hp : Algebra.trdeg k M = 3 := by rw [← hb'.cardinalMk_eq_trdeg]; simp
    exact ⟨curve_scaled_zero D hd hv t u,
      curve_shift_ne D hd hv hi (realizes_constants ρ hg) hi'
        (realizes_constants ρ (PermutesSeven.translate ρ hr h)) hw hp u⟩

end Septic
