import Septic.NinetyRecoverCanonical
import Septic.NinetyRecoverNumbers
import Septic.NinetyExactTarget

/-! Записка 52. §8. Степени полей выбранного нуля без условия разрешимости допустимой башней. -/
namespace Septic.Ninety
open IntermediateField Module Descent Diagram
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {K E F : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x w t : Label → Ω} {a b c l₀ p q r : Ω} {l : k}

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem bounded_numbers [Algebra ℚ k] (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k)
    (hl : Parameter l) (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    ∃ (E : IntermediateField k Ω) (w : Label → Ω) (s : labelField k w)
      (t : Label → Ω) (B : Quarter.Frame Ω),
      Compression L E (labelField k w) ∧ extensionDegree K E = 90 ∧
      Model l s (labelIn k w) ∧ gapGenus k (labelField k w) = 136 ∧
      Witness L E x w t B ∧ Target L w t B ∧
      extensionDegree K (coordinates K (branchQuad B) ⊓
        (L.restrictScalars k ⊔ crossField k t)) = 90 ∧
      ∃ n r : ℕ, n ∈ Finset.Icc 1 3 ∧ r ∣ 8 ∧
        extensionDegree K (coordinates K (branchQuad B)) = 90 * n ∧
        extensionDegree K (coordinates K (entries B)) = 90 * n * r := by
  intro K L
  let X := labelIn K x
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  have hK := oriented_trdeg hi ht x
  letI : Algebra.IsAlgebraic K Ω := algebraic_after_three hK ht
  have hn : Algebra.Transcendental k K := trdeg_ne_zero_iff.mp (by rw [hK]; norm_num)
  obtain ⟨v,hv⟩ := Algebra.Transcendental.transcendental (R:=k) (A:=K)
  letI : IsScalarTower k L Ω := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k K Ω,IsScalarTower.algebraMap_apply k K L,
      IsScalarTower.algebraMap_apply K L Ω]
  have hc : WithRecovery K v l ρ := prescribed_recovery ρ hv hk hl
    (finite_stage_fg L (oriented_fg k a b c x))
  obtain ⟨E,w,s,hE,hdeg,ha,m,hn',he⟩ := hc.compression (X:=X) hρ (fun _ => rfl) hx.inj
  have hw : Function.Injective w := fun _ _ he => m.inj (Subtype.ext he)
  obtain ⟨t,B,hs⟩ := witness ρ X hρ rfl hi hx (coeff_le_oriented k a b c x)
    (septic_crossRank hi hx ht) ht hK hE ha hw
  have ht' : Target L w t B := hs.target ρ X hρ (fun _ => rfl) hx.inj hE.curve hn'
  refine ⟨E,w,s,t,B,hE,hdeg,m,hn',hs,ht',?_⟩
  exact field_numbers ρ hE.base hE.full hdeg hs.1.chain (by rw [ht'.1]; exact he)
    (Descent.finite_coordinates _)

end Septic.Ninety
