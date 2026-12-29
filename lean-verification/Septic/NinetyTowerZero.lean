import Septic.NinetyBounds
import Septic.NinetyCriterion

/-! Записка 52. Нуль с заранее фиксированным λ достигается на допустимой полной ступени при разрешимости башней. -/
namespace Septic.Ninety
open IntermediateField Module Descent Diagram
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {K E F : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x w t : Label → Ω} {a b c l₀ p q r : Ω} {l : k}

def Admissible (L : IntermediateField K Ω) (x : Label → Ω) (l : k) : Prop :=
  ∃ (E F : IntermediateField k Ω) (w : Label → Ω) (s : labelField k w)
    (t : Label → Ω) (B : Quarter.Frame Ω),
    FullStage L E ∧ FullStage L F ∧ Tower E F ∧ coordinates K (entries B) ≤ F ∧
    Compression L E (labelField k w) ∧ Model l s (labelIn k w) ∧
    gapGenus k (labelField k w) = 136 ∧ Witness L E x w t B ∧ TraceZero F x t

theorem admissible [Algebra ℚ k] (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k) (hl : Parameter l)
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x) (ht : Algebra.trdeg k Ω = 3)
    (h : SolvableByTower (orientedBase k a b c x) (septicField k a b c x)) :
    Admissible (septicField k a b c x) x l := by
  let K := orientedBase k a b c x
  let L := septicField k a b c x
  let X := labelIn K x
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  have hX : Function.Injective X := fun _ _ he => hx.inj (congrArg L.val he)
  obtain ⟨R,hR,hL⟩ := h
  obtain ⟨A,tA,iA,hd⟩ := first_stage_drop (L:=L) hR (X 0).property
    (label_outside ρ X hρ hX 0) (hL (X 0).property)
  have hK := oriented_trdeg hi ht x
  obtain ⟨E,w,s,_,hs,_,_,hc,ha,m,hn⟩ := reach hk hl ρ X hρ (fun _ => rfl) hx.inj
    (oriented_fg k a b c x) hK ⟨tA,iA⟩ hd
  have hw : Function.Injective w := fun _ _ he => m.inj (Subtype.ext he)
  obtain ⟨t,B,hs'⟩ := witness ρ X hρ rfl hi hx (coeff_le_oriented k a b c x)
    (septic_crossRank hi hx ht) ht hK hc ha hw
  obtain ⟨_,F,_,_,_,hf,hb⟩ := hs'.2.2
  have hF : FullStage L F :=
    ⟨hs.tower.trans hf.tower,inter_aux hc.base hc.full hf⟩
  letI := oriented_stage_galois hi ht hF.tower.le
  have hw' := hs'.1.normal
  have hN : NormalSign F x t :=
    ⟨hw'.values.mono hb,hw'.distinct,hw'.one,hw'.three,hw'.full⟩
  exact ⟨E,F,w,s,t,B,hs,hF,hf.tower,hb,hc,m,hn,hs',
    zero_at ρ X hρ (fun _ => rfl) hx.inj hF.tower.le hF.inter (hF.tower.trdeg.trans hK) hN⟩

end Septic.Ninety
