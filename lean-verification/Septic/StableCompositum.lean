import Septic.PairedAction
import Septic.StableDegree
import Septic.StageDegrees

/-! Записка 50. Поле LD устойчиво над полем определения критической пары. Сравнение степеней через пересечение. -/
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

variable {L : IntermediateField K M} [IsGalois K L]

theorem stable_compositum (hk : K ≤ E) (ha : PairedAction E x t)
    (hi : Function.Injective x) (ht : Function.Injective t)
    [Normal E (stageField L E)] (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E))
    {X : Label → stageField L E} (hp : PermutesSeven π X) (he : ∀ i, (X i).val = x i) :
    StableInside (stageField L E) (L.restrictScalars k ⊔ crossField k t) := by
  intro τ u hu
  obtain ⟨g,rfl⟩ := π.surjective τ
  obtain ⟨σ,hσ,hs⟩ := ha.stable hi ht π hp he g
  rw [hσ]
  let R := L.restrictScalars k
  let C := R ⊔ crossField k t
  let φ : M ≃ₐ[K] M :=
    AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun a => σ.commutes (inclusion hk a)
  have hc : C ≤ C.comap (σ.restrictScalars k).toAlgHom := by
    refine sup_le ?_ (fun _ hz => (show crossField k t ≤ C from le_sup_right) (hs _ hz))
    intro v hv
    have hh : σ v ∈ R := by
      let z : L := ⟨v,hv⟩
      have hh : σ v = (φ.restrictNormal L z).val := (φ.restrictNormal_commutes L z).symm
      rw [hh]
      exact (φ.restrictNormal L z).property
    exact (show R ≤ C from le_sup_left) hh
  exact hc hu

set_option maxHeartbeats 850000 in
theorem compare_compositum (ρ : A7 ≃* (L ≃ₐ[K] L)) (X : Label → L)
    (hρ : PermutesSeven ρ X) (hx : ∀ i, (X i).val = x i)
    (hk : K ≤ E) (hm : E ⊓ L.restrictScalars k = K) (ha : PairedAction E x t)
    (hi : Function.Injective x) (ht : Function.Injective t)
    (hd : crossField k t ≤ L.restrictScalars k ⊔ E) :
    let C := L.restrictScalars k ⊔ crossField k t
    let F := E ⊓ C
    F ⊔ L.restrictScalars k = C ∧ extensionDegree F E = extensionDegree C E := by
  intro C F
  letI := stage_galois L hk
  letI : Normal E (stageField L E) := IsGalois.to_normal
  obtain ⟨π,hπ⟩ := stage_action ρ X hρ hk hm
  have hs := stable_compositum hk ha hi ht π (X := stageValue L E ∘ X) hπ hx
  have hc : C ≤ E ⊔ L.restrictScalars k := sup_le le_sup_right (hd.trans_eq (sup_comm _ _))
  have hl : C ≤ (stageField L E).restrictScalars k := by rw [stageField_eq];exact hc
  obtain ⟨g,hg⟩ := moveLabel 0 1
  have hn : x 0 ∉ E := by
    intro h₀
    obtain ⟨σ,hσ,_⟩ := ha g
    have he : σ (x 0) = x 0 := σ.commutes (⟨_,h₀⟩ : E)
    rw [hσ,hg] at he
    exact hi.ne (by decide : (1:Label) ≠ 0) he
  have h₀ : x 0 ∈ C := by
    rw [← hx]
    exact (show L.restrictScalars k ≤ C from le_sup_left) (X 0).property
  have hg' := (stable_degree π hl hs h₀ hn).1
  obtain ⟨he,hf⟩ := stage_compare ρ hk hm (D := C) le_sup_left hc hg'
  refine ⟨he,hf.trans ?_⟩
  have hv : E ⊔ L.restrictScalars k = C ⊔ E :=
    le_antisymm (sup_le le_sup_right (le_sup_left.trans le_sup_left))
      (sup_le hc le_sup_left)
  rw [hv,degree_sup]

end Septic.Descent
