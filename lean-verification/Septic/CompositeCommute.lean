import Septic.PairedAction

/-! Записка 50. Коммутирование на композите при раздельной фиксации двух нормальных полей. -/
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

theorem agree_sup (σ τ : M ≃ₐ[k] M)
    (he : ∀ x ∈ E, σ x = τ x) (hd : ∀ x ∈ D, σ x = τ x) :
    ∀ x ∈ E ⊔ D, σ x = τ x := by
  intro x hx
  rw [IntermediateField.sup_def] at hx
  induction hx using adjoin_induction with
  | mem z hz => exact hz.elim (he _) (hd _)
  | algebraMap a => rw [σ.commutes,τ.commutes]
  | add z w _ _ hz hw => rw [map_add,map_add,hz,hw]
  | inv z _ hz => rw [map_inv₀,map_inv₀,hz]
  | mul z w _ _ hz hw => rw [map_mul,map_mul,hz,hw]

def lowerAut (h : K ≤ E) (σ : M ≃ₐ[E] M) : M ≃ₐ[K] M :=
  AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun a => σ.commutes (inclusion h a)

variable {L N : IntermediateField K M} [IsGalois K L] [IsGalois K N]

theorem in_normal (σ : M ≃ₐ[K] M) {x : M} (h : x ∈ L.restrictScalars k) :
    σ x ∈ L.restrictScalars k := by
  let z : L := ⟨_,h⟩
  have he : σ x = (σ.restrictNormal L z).val := (σ.restrictNormal_commutes L z).symm
  rw [he]
  exact (σ.restrictNormal L z).property

theorem commute_composite (σ τ : M ≃ₐ[K] M)
    (hs : ∀ x ∈ L, σ x = x) (ht : ∀ x ∈ N, τ x = x) :
    ∀ x ∈ L.restrictScalars k ⊔ N.restrictScalars k, σ (τ x) = τ (σ x) := by
  refine agree_sup (E := L.restrictScalars k) (D := N.restrictScalars k)
    ((τ.trans σ).restrictScalars k) ((σ.trans τ).restrictScalars k) ?_ ?_
  · intro x hx
    change σ (τ x) = τ (σ x)
    rw [hs x hx,hs _ (in_normal (L := L) τ hx)]
  intro x hx
  change σ (τ x) = τ (σ x)
  rw [ht x hx,ht _ (in_normal (L := N) σ hx)]

end Septic.Descent
