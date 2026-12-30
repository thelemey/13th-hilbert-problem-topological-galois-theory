import Septic.PlacesNewDivisor
import Septic.Composite
import Septic.NinetySeptic

/-! Записка 59. §5. Полная группа разложения и тривиальная инерция на композите при любой конечной смене базы с тривиальным пересечением. -/
namespace Septic.Places
open IntermediateField HasseWitt
open scoped Classical IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem UnramifiedFull.restrict {E : Type} [Field E] [Algebra K E] [Algebra E Ω]
    [IsScalarTower K E Ω] {V : ValuationSubring Ω} (h : UnramifiedFull K V) :
    UnramifiedFull E V := by
  constructor
  · apply eq_top_iff.mpr
    intro σ _
    have hh : σ.restrictScalars K ∈ decomposition K V := by rw [h.1];trivial
    exact fun x => hh x
  intro σ hs
  have he := h.2 (σ.restrictScalars K) hs
  exact AlgEquiv.ext fun a => DFunLike.congr_fun he a

theorem proposition [Algebra ℂ K] {L E : IntermediateField K Ω}
    [IsGalois K L] [FiniteDimensional K E]
    (hg : (⊤ : IntermediateField ℂ K).FG) (hd : Algebra.trdeg ℂ K = 3)
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (hi : E ⊓ L = ⊥) :
    Nonempty (A7 ≃* (composite L E ≃ₐ[E] composite L E)) ∧
    ∃ V : ValuationSubring (composite L E), Divisorial ℂ (restrictPlace K V) ∧
      UnramifiedFull E V := by
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite K L
  let M := composite L E
  obtain ⟨e,_⟩ := base_change_equiv (toComposite L E) (composite_generated L E)
    (composite_intersection L E hi)
  let π := ρ.trans e.symm
  letI : IsGalois E M := isGalois_composite L E
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  letI : FiniteDimensional K M := FiniteDimensional.trans K E M
  letI : Algebra ℂ M := ((algebraMap K M).comp (algebraMap ℂ K)).toAlgebra
  letI : IsScalarTower ℂ K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨V,hv,hf⟩ := new_divisor (Ω:=M) Ninety.enough_complex_constants hg hd
  exact ⟨⟨π⟩,V,hv,hf.restrict⟩

def NewPlace [Algebra ℂ K] (L E : IntermediateField K Ω) : Prop :=
  Nonempty (A7 ≃* (composite L E ≃ₐ[E] composite L E)) ∧
    ∃ V : ValuationSubring (composite L E), Divisorial ℂ (restrictPlace K V) ∧
      UnramifiedFull E V

set_option maxHeartbeats 600000 in
omit [Algebra K Ω] in
theorem septic_proposition [Algebra ℂ Ω] [IsAlgClosed Ω] [CharZero Ω]
    {a b c : Ω} {x : Label → Ω} (hi : AlgebraicIndependent ℂ ![a,b,c])
    (hx : RootLabels a b c x) (ht : Algebra.trdeg ℂ Ω = 3) :
    let B := orientedBase ℂ a b c x
    let L := septicField ℂ a b c x
    ∀ E : IntermediateField B Ω, FiniteDimensional B E → E ⊓ L = ⊥ →
      NewPlace L E := by
  intro B L E hE he
  obtain ⟨_,_,ρ,_⟩ := septic_group hi hx ht
  exact proposition (top_fg (oriented_fg ℂ a b c x)) (oriented_trdeg hi ht x) ρ he

end Septic.Places
