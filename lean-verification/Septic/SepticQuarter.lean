import Septic.QuarterStage
import Septic.QuarterLift

/-! Записка 49, теорема 1. Два равносильных условия на
правую семёрку после общего эллиптического сдвига. -/
namespace Septic
open IntermediateField Quarter

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def QuarterAt {K : IntermediateField k Ω} (L : IntermediateField K Ω)
    (x : Label → L) (condition : Cardinal → Prop) : Prop :=
  ∃ E : IntermediateField k Ω, FullStage L E ∧
    ∃ (ρ : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)) (t : Label → stageField L E),
      let X := stageValue L E ∘ x
      PermutesSeven ρ X ∧ EllipticShift k ρ X t ∧ Function.Injective t ∧
        condition (crossRank k t)

variable [CharZero k] [IsAlgClosed k] [CharZero Ω] [IsAlgClosed Ω]
    {a b c : Ω} {x : Label → Ω}

theorem septic_quarter_criterion (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) (condition : Cardinal → Prop)
    (hone : condition 1) (hsmall : ∀ r, condition r → r < 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    SolvableByTower K L ↔ QuarterAt L (labelIn K x) condition := by
  intro K L
  let y := labelIn K x
  have hj : Function.Injective y := fun _ _ he => hx.inj (congrArg L.val he)
  constructor
  · intro H
    obtain ⟨E,hE,ρ,T,hρ,hT,hjT,hr,hw⟩ := quarter_stage hi hx ht H
    obtain ⟨t,hs,hj',he⟩ := of_normal_values hρ (stage_injective E hj) hT hjT hw
    exact ⟨E,hE,ρ,t,hρ,hs,hj',by rw [he,hr]; exact hone⟩
  · rintro ⟨E,hE,ρ,t,hρ,hs,hj',hr⟩
    obtain ⟨_,hg,π,hπ⟩ := septic_group hi hx ht
    apply (tower_iff_theta π y hπ hj).mpr
    have hp := hs.permutes
    exact ⟨E,hE.tower,hE.inter,ρ,t,hρ,hp,hj',
      (theta_zero_iff (realizes_constants ρ hp) hj').mpr (hsmall _ hr)⟩

theorem septic_quarter (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    let y := labelIn K x
    (SolvableByTower K L ↔ QuarterAt L y (fun r => r = 1)) ∧
    (SolvableByTower K L ↔ QuarterAt L y (fun r => r ≤ 2)) := by
  exact ⟨septic_quarter_criterion hi hx ht _ rfl (by rintro r rfl; norm_num),
    septic_quarter_criterion hi hx ht _ (by norm_num)
      (fun r h => lt_of_le_of_lt h (by norm_num))⟩

end Septic
