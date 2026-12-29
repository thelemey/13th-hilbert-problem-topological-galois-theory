import Septic.NormalAll
import Septic.CompositeCommute
import Septic.AmbientFixed

/-! Записка 50. Если N нормально, E ⊂ N и L ⊄ N, то N ∩ LE = E. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {a b c d e p q r v : M}
open Quarter
variable {K E : IntermediateField k M} {B G : Frame M} {x y : Label → M}

variable {L N : IntermediateField K M} [IsGalois K L] [IsGalois K N]
    [IsGalois K M] [IsAlgClosed M] [CharZero M]

theorem normal_meet (ρ : A7 ≃* (L ≃ₐ[K] L)) (hn : ¬ L ≤ N)
    (hk : K ≤ E) (he : E ≤ N.restrictScalars k) :
    N.restrictScalars k ⊓ (L.restrictScalars k ⊔ E) = E := by
  refine le_antisymm ?_ (le_inf he le_sup_right)
  rintro x ⟨hu,hx⟩
  apply fixed_over
  intro σ
  let φ := lowerAut hk σ
  obtain ⟨τ,hτ,ht⟩ := normal_all ρ hn (φ.restrictNormal L)
  have hl (y) (hy : y ∈ L.restrictScalars k) : φ y = τ y := by
    let z : L := ⟨_,hy⟩
    have hh := τ.restrictNormal_commutes L z
    rw [ht,φ.restrictNormal_commutes L z] at hh
    exact hh
  have hf (y) (hy : y ∈ E) : φ y = τ y :=
    (show σ y = y from σ.commutes (⟨_,hy⟩ : E)).trans (hτ y (he hy)).symm
  exact (agree_sup (φ.restrictScalars k) (τ.restrictScalars k) hl hf x hx).trans (hτ x hu)

end Septic.Descent
