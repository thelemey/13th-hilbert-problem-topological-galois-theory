import Septic.NinetyWitness
import Septic.NinetyMinimum
import Septic.SepticDescent

/-! Записка 52. Верхние границы §7 для степеней полей данных над исходной базой септики. -/
namespace Septic.Ninety
open IntermediateField Module Descent Diagram
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {K E F : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x w t : Label → Ω} {a b c l₀ p q r : Ω} {l : k}

def Bounded (L : IntermediateField K Ω) (x : Label → Ω) : Prop :=
  ∃ (E : IntermediateField k Ω) (w : Label → Ω) (l : k) (s : labelField k w)
    (t : Label → Ω) (B : Quarter.Frame Ω),
    Compression L E (labelField k w) ∧ extensionDegree K E = 90 ∧
    Model l s (labelIn k w) ∧ gapGenus k (labelField k w) = 136 ∧ Witness L E x w t B ∧
    0 < extensionDegree K (coordinates K (branchQuad B)) ∧
    extensionDegree K (coordinates K (branchQuad B)) ≤ 270 ∧
    0 < extensionDegree K (coordinates K (entries B)) ∧
    extensionDegree K (coordinates K (entries B)) ≤ 2160

theorem Attained.bounds [IsGalois K L] (h : Attained L x)
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (X : Label → L) (hp : PermutesSeven ρ X)
    (hX : L.val ∘ X = x) (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (hk : coeffField k a b c ≤ K) (ht : Algebra.trdeg k Ω = 3)
    (hK : Algebra.trdeg k K = 3) : Bounded L x := by
  obtain ⟨E,w,l,s,hc,hn,ha,m,hg⟩ := h
  have hw : Function.Injective w := fun _ _ he => m.inj (Subtype.ext he)
  obtain ⟨t,B,hs⟩ := witness ρ X hp hX hi hx hk (septic_crossRank hi hx ht) ht hK hc ha hw
  obtain ⟨h₁,h₀⟩ := upper_bounds ρ hc.base hc.full hn hs.1.chain (hs.2.1.trans hc.inside)
  letI := algebraic_after_three hK ht
  exact ⟨E,w,l,s,t,B,hc,hn,m,hg,hs,Descent.finite_coordinates _,h₁,Descent.finite_coordinates _,h₀⟩

theorem septic_bounds [Algebra ℚ k] (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k)
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) : Bounded (septicField k a b c x) x := by
  obtain ⟨_,_,ρ,hρ⟩ := septic_group hi hx ht
  exact (septic_attained hk hi hx ht).bounds ρ _ hρ rfl hi hx (coeff_le_oriented k a b c x) ht
    (oriented_trdeg hi ht x)

theorem complex_bounds [Algebra ℂ Ω] (hi : AlgebraicIndependent ℂ ![a,b,c])
    (hx : RootLabels a b c x) (ht : Algebra.trdeg ℂ Ω = 3) :
    Bounded (septicField ℂ a b c x) x :=
  septic_bounds enough_complex_constants hi hx ht

end Septic.Ninety
