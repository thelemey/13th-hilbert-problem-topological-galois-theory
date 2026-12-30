import Septic.PlacesGlobal
import Septic.PlacesLocalCriterion
import Septic.PlacesApproximation

/-! Записка 59. §§1–3. Полная глобальная группа и локальные p-группы в одном утверждении. -/
namespace Septic.Places
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra K Ω] [Algebra k Ω]
    [IsScalarTower k K Ω] {L : IntermediateField K Ω} [IsGalois K L]
    {ρ : A7 ≃* (L ≃ₐ[K] L)}
open HasseWitt
variable [CharZero K] [IsGalois K Ω] [IsAlgClosed Ω] {E : IntermediateField K Ω}

def LocalOn (L E : IntermediateField K Ω) (T : Set (ValuationSubring K)) : Prop :=
  ∀ W : ValuationSubring (composite L E), restrictPlace K W ∈ T →
    LocalResult (ringChar (Resid (restrictPlace K W))) (decomposition E W)

omit [IsAlgClosed Ω] in
theorem local_on (hn : ¬ HasCompression k ρ) (he : E ≤ generation k K Ω)
    {s : Set Ω} (hs : Tests ρ s) {T : Set (ValuationSubring K)}
    (ha : ∀ V : ValuationSubring Ω, restrictPlace K V ∈ T → Approximates s E V) :
    LocalOn L E T := by
  obtain ⟨_,_,π,hπ⟩ := global_group hn he
  intro W
  obtain ⟨V,rfl⟩ := prolong Ω W
  intro hv
  rw [restrict_twice] at hv
  exact local_criterion hs (ha V hv) π hπ

theorem theorem_one (hn : ¬ HasCompression k ρ) :
    let F := generation k K Ω
    F ⊓ L = ⊥ ∧ IsGalois F (composite L F) ∧
    (∃ π : A7 ≃* (composite L F ≃ₐ[F] composite L F),
      ∀ g a, π g (toComposite L F a) = toComposite L F (ρ g a)) ∧
    LocalOn L F {W | Low k W} := by
  intro F
  obtain ⟨hi,hg,hπ⟩ := global_group hn (E:=F) le_rfl
  obtain ⟨s,_,hz,hs⟩ := finite_tests ρ
  refine ⟨hi,hg,hπ,local_on hn le_rfl hs ?_⟩
  intro V hv z h
  exact approximate V (show Low k (restrictPlace K V) from hv)
    (fun e => hz (e ▸ h))

end Septic.Places
