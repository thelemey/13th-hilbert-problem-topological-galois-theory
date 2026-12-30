import Septic.PlacesTower
import Septic.PlacesTheoremOne
import Septic.PlacesCompactTests

/-! Записка 59. §4. Одно поле с исходными аргументами и сохранением только p-подгрупп над всем компактом. -/
namespace Septic.Places
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra K Ω] [Algebra k Ω]
    [IsScalarTower k K Ω] {L : IntermediateField K Ω} [IsGalois K L]
    {ρ : A7 ≃* (L ≃ₐ[K] L)}
open HasseWitt
variable [CharZero K] [IsGalois K Ω] [IsAlgClosed Ω] {E : IntermediateField K Ω}

variable {T : Set (ValuationSubring K)}

theorem theorem_two (hn : ¬ HasCompression k ρ) (hc : IsCompact T) (ht : ∀ W ∈ T, Low k W) :
    ∃ E : IntermediateField K Ω, Original k E ∧
      Tower ((⊥ : IntermediateField K Ω).restrictScalars k) (E.restrictScalars k) ∧
      FiniteDimensional K E ∧ E ≤ generation k K Ω ∧ E ⊓ L = ⊥ ∧
      IsGalois E (composite L E) ∧
      (∃ π : A7 ≃* (composite L E ≃ₐ[E] composite L E),
        ∀ g a, π g (toComposite L E a) = toComposite L E (ρ g a)) ∧ LocalOn L E T := by
  obtain ⟨s,hs,hz,hh⟩ := finite_tests ρ
  obtain ⟨B,hb,hl,hr⟩ := uniform_finite hc ht hs hz
  obtain ⟨E,he,hu⟩ := finite_inside hb hl
  obtain ⟨hi,hg,hπ⟩ := global_group hn he.inside
  refine ⟨E,he,he.tower,he.finite,he.inside,hi,hg,hπ,local_on hn he.inside hh ?_⟩
  intro V hv z h
  obtain ⟨y,hy,hr'⟩ := hr V hv z h
  exact ⟨y,hu hy,hr'⟩

theorem finite_seventeen (hn : ¬ HasCompression k ρ) (hc : T.Finite)
    (ht : ∀ W ∈ T, Low k W) (hp : ∀ W ∈ T, ringChar (Resid W) = 17) :
    ∃ E : IntermediateField K Ω, Original k E ∧ E ⊓ L = ⊥ ∧
      Nonempty (A7 ≃* (composite L E ≃ₐ[E] composite L E)) ∧
      ∀ W : ValuationSubring (composite L E), restrictPlace K W ∈ T →
        decomposition E W = ⊥ := by
  obtain ⟨E,he,_,_,_,hi,_,⟨π,_⟩,hl⟩ := theorem_two hn hc.isCompact ht
  refine ⟨E,he,hi,⟨π⟩,fun W hw => (hl W hw).tame ?_⟩
  rw [hp _ hw]
  decide

end Septic.Places
