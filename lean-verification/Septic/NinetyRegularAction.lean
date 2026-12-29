import Septic.ExtendConstants
import Septic.NinetySectionTransport

/-! Записка 52. Продолжение действия с алгебраического расширения с фиксацией регулярного поля. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField TensorProduct
variable {B E M N Ω : Type} [Field B] [Field E] [Field M] [Field N] [Field Ω]
    [Algebra B E] [Algebra E Ω] [Algebra B Ω] [IsScalarTower B E Ω] [Algebra B N]

theorem regular_action [CharZero B] [Algebra.IsAlgebraic B N] [IsAlgClosed Ω]
    (hc : algebraicClosure B E = ⊥) (j : N →ₐ[B] Ω) (β : N ≃ₐ[B] N) :
    ∃ σ : Ω ≃ₐ[E] Ω, ∀ b : N, σ (j b) = j (β b) := by
  obtain ⟨T,e,_,he⟩ := tensor_inside hc j
  obtain ⟨γ,hγ⟩ := tensor_pair e (AlgEquiv.refl : E ≃ₐ[B] E) β
  obtain ⟨τ,hτ⟩ := extend_ambient (M := Ω) γ.toRingEquiv
  have hh (a : E) (b : N) : τ (algebraMap E Ω a * j b) =
      algebraMap E Ω a * j (β b) := by
    have hu : τ (e (a ⊗ₜ[B] b) : Ω) = (γ (e (a ⊗ₜ[B] b)) : Ω) :=
      hτ (e (a ⊗ₜ[B] b))
    rw [hγ,he,he] at hu
    exact hu
  have hf (a : E) : τ (algebraMap E Ω a) = algebraMap E Ω a := by
    simpa only [map_one,mul_one] using hh a 1
  refine ⟨AlgEquiv.ofRingEquiv hf,fun b => ?_⟩
  simpa only [map_one,one_mul] using hh 1 b

theorem regular_primitive [FiniteDimensional B N] (hc : algebraicClosure B E = ⊥)
    (j : N →ₐ[B] Ω) {z : N} (hz : B⟮z⟯ = ⊤) :
    IsAlgebraic B (j z) ∧ finrank E E⟮j z⟯ = finrank B N ∧
      ∀ a : N, j a ∈ E⟮j z⟯ := by
  have ha := Algebra.IsAlgebraic.isAlgebraic (R := B) z
  have hb : IsAlgebraic B (j z) := ha.algHom j
  refine ⟨hb,?_,?_⟩
  · rw [adjoin.finrank (hb.tower_top E).isIntegral, regular_degree hc hb,
      minpoly.algHom_eq j j.injective, ← adjoin.finrank ha.isIntegral, hz,
      IntermediateField.finrank_top']
  have hl : B⟮z⟯ ≤ (E⟮j z⟯.restrictScalars B).comap j :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self E (j z))
  rw [hz] at hl
  exact fun a => hl (show a ∈ (⊤ : IntermediateField B N) from True.intro)

end Septic.Ninety
