import Septic.FieldDegrees
import Septic.RestrictGalois

/-! Записка 50. Ограничение действия на устойчивое подполе и степень над его пересечением с базой. -/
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
open Module

variable {T : IntermediateField E M}

def StableInside (T : IntermediateField E M) (D : IntermediateField k M) : Prop :=
  ∀ σ : T ≃ₐ[E] T, ∀ u : T, u.val ∈ D → (σ u).val ∈ D

theorem galois_comap {J R : Type} [Field J] [Field R] [Algebra J R] [Algebra J M]
    (j : R →ₐ[J] M) (V : IntermediateField J M)
    (hv : ∀ v ∈ V, v ∈ Set.range j) [FiniteDimensional J (V.comap j)]
    [IsGalois J (V.comap j)] (τ : A7 ≃* (V.comap j ≃ₐ[J] V.comap j)) :
    finrank J V = Nat.card A7 ∧ IsGalois J V ∧ Nonempty (A7 ≃* (V ≃ₐ[J] V)) := by
  let A := V.comap j
  let f : A →ₐ[J] V := (j.comp A.val).codRestrict V.toSubalgebra (fun x => x.property)
  have he : Function.Surjective f := by
    intro v
    obtain ⟨x,hx⟩ := hv _ v.property
    exact ⟨⟨x,show j x ∈ V by rw [hx];exact v.property⟩,Subtype.ext hx⟩
  let e := AlgEquiv.ofBijective f ⟨f.injective,he⟩
  exact ⟨e.toLinearEquiv.finrank_eq.symm.trans ((IsGalois.card_aut_eq_finrank J A).symm.trans
    (Nat.card_congr τ.toEquiv.symm)),IsGalois.of_algEquiv e,⟨τ.trans e.autCongr⟩⟩

set_option maxHeartbeats 600000 in
theorem stable_degree [IsGalois E T] (π : A7 ≃* (T ≃ₐ[E] T))
    (hl : D ≤ T.restrictScalars k) (hs : StableInside T D)
    {x : M} (hx : x ∈ D) (hne : x ∉ E) :
    extensionDegree (E ⊓ D) D = Nat.card A7 ∧
      let J := E ⊓ D
      let V := extendScalars (show J ≤ D from inf_le_right)
      IsGalois J V ∧ Nonempty (A7 ≃* (V ≃ₐ[J] V)) := by
  let J := E ⊓ D
  have he : J ≤ E := inf_le_left
  have hd : J ≤ D := inf_le_right
  let V := extendScalars hd
  letI : Algebra J E := (inclusion he).toAlgebra
  letI : IsScalarTower J E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower J E T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower J T M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j := IsScalarTower.toAlgHom J T M
  let A := V.comap j
  have ha (g : A7) (z : T) (hz : z ∈ A) : π g z ∈ A := hs (π g) z hz
  have hc (a : E) (hz : algebraMap E T a ∈ A) : ∃ c : J, algebraMap J E c = a :=
    ⟨⟨a.val,a.property,hz⟩,rfl⟩
  obtain ⟨hf,hg,hp⟩ := restricted_galois π A ha hc
  let w : T := ⟨_,hl hx⟩
  have hw : w ∉ (⊥ : IntermediateField E T) := by
    intro hh
    obtain ⟨a,he'⟩ := mem_bot.mp hh
    exact hne ((show a.val = x from congrArg T.val he') ▸ a.property)
  have hi := (restricted_faithful π A ha (z := w) hx hw).1
  rw [degree_eq hd]
  exact galois_comap j V (fun v hv => ⟨⟨v,hl hv⟩,rfl⟩) (MulEquiv.ofBijective _ ⟨hi,hp⟩)

end Septic.Descent
