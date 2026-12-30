import Septic.NinetyRecoverPair
import Septic.NinetyRecoverReach
import Septic.NinetyExactTarget

/-! Записка 52. §8. Следствие о делимости для фиксированной цели непосредственно из общего сечения. -/
namespace Septic.Ninety
open IntermediateField Module Descent Diagram
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {K E F : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x w t : Label → Ω} {a b c l₀ p q r : Ω} {l : k}

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem admissible_divisibility [Algebra ℚ k] (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k)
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
      Target L w t B ∧ Multiple (L.restrictScalars k) w ∧
      90 ∣ extensionDegree K (coordinates K (branchQuad B)) ∧
      90 ∣ extensionDegree K (coordinates K (entries B)) := by
  intro K L
  let X := labelIn K x
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  have hX : Function.Injective X := fun _ _ he => hx.inj (congrArg L.val he)
  obtain ⟨R,hR,hL⟩ := h
  obtain ⟨A,tA,iA,hd⟩ := first_stage_drop (L:=L) hR (X 0).property
    (label_outside ρ X hρ hX 0) (hL (X 0).property)
  have hK := oriented_trdeg hi ht x
  letI : Algebra.IsAlgebraic K Ω := algebraic_after_three hK ht
  letI : Algebra.IsAlgebraic (L.restrictScalars k) Ω := by
    letI : Algebra K (L.restrictScalars k) := (inclusion (base_le L)).toAlgebra
    letI : IsScalarTower K (L.restrictScalars k) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact ⟨fun z => (Algebra.IsAlgebraic.isAlgebraic (R:=K) z).tower_top _⟩
  obtain ⟨E,w,s,hm,_,hs,_,_,hc,ha,m,hn⟩ := divisible_reach hk hl ρ X hρ (fun _ => rfl) hx.inj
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
  have ht' : Target L w t B := hs'.target ρ X hρ (fun _ => rfl) hx.inj hc.curve hn
  have hdv := hs'.divisibility ρ hm ht'.1
  exact ⟨E,F,w,s,t,B,hs,hF,hf.tower,hb,hc,m,hn,hs',
    zero_at ρ X hρ (fun _ => rfl) hx.inj hF.tower.le hF.inter (hF.tower.trdeg.trans hK) hN,ht',hm,hdv⟩

end Septic.Ninety
