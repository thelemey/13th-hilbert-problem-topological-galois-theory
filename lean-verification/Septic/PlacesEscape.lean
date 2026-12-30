import Septic.PlacesProposition
import Septic.PlacesTheoremTwo

/-! Записка 59. §5. Порядок кванторов. На том же конечном этапе есть новый дивизор вне всего заданного компакта. -/
namespace Septic.Places
open IntermediateField HasseWitt
open scoped Classical IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

open Descent

theorem escape [Algebra ℂ K] [Algebra ℂ Ω] [IsScalarTower ℂ K Ω]
    [CharZero K] [IsGalois K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω}
    [IsGalois K L] {ρ : A7 ≃* (L ≃ₐ[K] L)} {T : Set (ValuationSubring K)}
    (hg : (⊤ : IntermediateField ℂ K).FG) (hd : Algebra.trdeg ℂ K = 3)
    (hn : ¬ HasCompression ℂ ρ) (hc : IsCompact T) (ht : ∀ W ∈ T, Low ℂ W) :
    ∃ E : IntermediateField K Ω, Original ℂ E ∧ FiniteDimensional K E ∧ E ⊓ L = ⊥ ∧
      Nonempty (A7 ≃* (composite L E ≃ₐ[E] composite L E)) ∧ LocalOn L E T ∧
      ∃ V : ValuationSubring (composite L E), Divisorial ℂ (restrictPlace K V) ∧
        restrictPlace K V ∉ T ∧ UnramifiedFull E V := by
  obtain ⟨E,he,_,hf,_,hi,_,_,hl⟩ := theorem_two hn hc ht
  obtain ⟨hπ,V,hv,hg'⟩ := proposition hg hd ρ hi
  exact ⟨E,he,hf,hi,hπ,hl,V,hv,fun h => (hl V h).proper hg'.1,hg'⟩

end Septic.Places
