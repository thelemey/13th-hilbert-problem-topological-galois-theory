import Septic.CriticalPoint
import Septic.SepticFractionGenus

/-! Записка 45. В случае размеченных критических точек достаточно
одного конечного нуля вронскиана, в том числе при полюсе функции. -/
namespace Septic
open IntermediateField Polynomial
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x z : Label → Ω} {E : IntermediateField k Ω} {P Q : E[X]}

theorem marked_critical_genus
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) (hf : E.FG)
    (h : FractionValues P Q x z) (hp : P.natDegree ≤ 2) (hq : Q.natDegree ≤ 2)
    (hz : crossRank k z = 2) {r : E}
    (hw : (derivative P * Q - P * derivative Q).eval r = 0) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    K ≤ E → E ⊓ L.restrictScalars k = K →
    15 ≤ targetGenus ((stageField L E).val.restrictScalars k) z := by
  intro K L hle he
  let t := labelIn K x
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  have hh : Function.Injective t := fun _ _ he => hx.inj (congrArg L.val he)
  obtain ⟨π,hπ⟩ := stage_action ρ t hρ hle he
  have hv : PermutesSeven π (stageValue L E ∘ t) := hπ
  have hg' : FractionValues P Q ((stageField L E).val ∘ (stageValue L E ∘ t)) z := h
  obtain ⟨w,hw',hw''⟩ := hg'.transport le_rfl hv
  have hn : z 0 ∉ E := by
    rw [← hw''] at hz ⊢
    exact outside_of_rank hw' hz
  exact (septic_fraction_genus hi hx ht hf h hp hq hz hle he).1
    (h.rational_critical hp hq (orbit_outside_stage hv (stage_injective E hh)) hn hw)

end Septic
