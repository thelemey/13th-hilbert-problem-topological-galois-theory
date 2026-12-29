import Septic.NinetyTarget

/-! Записка 52. Равенство поля двойных отношений полю фиксированной цели на допустимой ступени и для ограниченного нуля. -/
namespace Septic.Ninety
open IntermediateField Module Descent Diagram
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [Algebra k Ω]
    {K E C D : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x w t : Label → Ω} {a b c : Ω} {B : Quarter.Frame Ω} {l : k}

def Target (L : IntermediateField K Ω) (w t : Label → Ω) (B : Quarter.Frame Ω) : Prop :=
  crossField k t = labelField k w ∧
  labelField k w ≤ L.restrictScalars k ⊔ coordinates K (branchQuad B) ∧
  SevenOver (coordinates K (branchQuad B)) (labelField k w)

variable [IsAlgClosed Ω]

theorem exact_admissible [Algebra ℚ k] (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k)
    (hl : Parameter l) (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3)
    (h : SolvableByTower (orientedBase k a b c x) (septicField k a b c x)) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    ∃ (E F : IntermediateField k Ω) (w : Label → Ω) (s : labelField k w)
      (t : Label → Ω) (B : Quarter.Frame Ω),
      FullStage L E ∧ FullStage L F ∧ Tower E F ∧ coordinates K (entries B) ≤ F ∧
      Compression L E (labelField k w) ∧ Model l s (labelIn k w) ∧
      gapGenus k (labelField k w) = 136 ∧ Witness L E x w t B ∧ TraceZero F x t ∧
      Target L w t B := by
  intro K L
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  obtain ⟨E,F,w,s,t,B,hE,hF,hT,hB,hc,m,hn,hw,hz⟩ := admissible hk hl hi hx ht h
  exact ⟨E,F,w,s,t,B,hE,hF,hT,hB,hc,m,hn,hw,hz,
    hw.target ρ _ hρ (fun _ => rfl) hx.inj hc.curve hn⟩

theorem exact_bounded [Algebra ℚ k] (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k)
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    ∃ (E : IntermediateField k Ω) (w : Label → Ω) (l : k) (s : labelField k w)
      (t : Label → Ω) (B : Quarter.Frame Ω),
      Compression L E (labelField k w) ∧ extensionDegree K E = 90 ∧
      Model l s (labelIn k w) ∧ gapGenus k (labelField k w) = 136 ∧
      Witness L E x w t B ∧ Target L w t B ∧
      0 < extensionDegree K (coordinates K (branchQuad B)) ∧
      extensionDegree K (coordinates K (branchQuad B)) ≤ 270 ∧
      0 < extensionDegree K (coordinates K (entries B)) ∧
      extensionDegree K (coordinates K (entries B)) ≤ 2160 := by
  intro K L
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  obtain ⟨E,w,l,s,t,B,hc,hd,m,hn,hw,hh⟩ := septic_bounds hk hi hx ht
  exact ⟨E,w,l,s,t,B,hc,hd,m,hn,hw,
    hw.target ρ _ hρ (fun _ => rfl) hx.inj hc.curve hn,hh⟩

end Septic.Ninety
