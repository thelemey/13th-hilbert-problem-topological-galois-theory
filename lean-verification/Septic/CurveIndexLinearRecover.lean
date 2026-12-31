import Septic.CurveIndexLinearTwist

/-! Записка 04. §7, лемма 4. Эквивариантность следует из неподвижности координат после замены базиса. -/
namespace Septic.CurveIndex
open Finset Matrix IntermediateField
open scoped Classical Matrix IntermediateField
variable {C₀ E M I : Type} [Field C₀] [Field E] [Field M] [Algebra C₀ E]
    [Algebra C₀ M] [Algebra E M] [IsScalarTower C₀ E M] [Fintype I] [DecidableEq I]
    {V : Matrix I I E} {B : Matrix I I C₀} {G : Type} [Group G]
    {σ : G →* (E ≃ₐ[C₀] E)} {R : G →* Matrix I I C₀} {x : I → M}

theorem vector_equivariant (hv : IsUnit V.det)
    (hV : ∀ g i j, σ g (V i j) = ∑ l, V i l * algebraMap C₀ E (R g l j))
    {ρ : G →* (M ≃ₐ[C₀] M)} (hρ : ∀ g a, ρ g (algebraMap E M a) = algebraMap E M (σ g a))
    (hf : ∀ g i, ρ g ((changeMatrix M V *ᵥ x) i) = (changeMatrix M V *ᵥ x) i) (g : G) :
    ρ g ∘ x = changeMatrix M (R g⁻¹) *ᵥ x := by
  have he := (transport_vector (hρ g) (hV g) x).symm.trans (funext (hf g))
  have hi := congrArg (fun z => (changeMatrix M V)⁻¹ *ᵥ z) he
  dsimp only at hi
  rw [inverse_recover (change_regular M hv),inverse_recover (change_regular M hv)] at hi
  have hm : changeMatrix M (R g⁻¹) * changeMatrix M (R g) = 1 := by
    change (algebraMap C₀ M).mapMatrix (R g⁻¹) * (algebraMap C₀ M).mapMatrix (R g) = _
    rw [← map_mul,← map_mul,inv_mul_cancel,map_one,map_one]
  conv => rhs; rw [← hi,Matrix.mulVec_mulVec,hm,Matrix.one_mulVec]

end Septic.CurveIndex
