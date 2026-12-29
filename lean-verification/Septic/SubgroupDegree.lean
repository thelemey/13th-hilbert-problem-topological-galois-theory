import Septic.StageDegrees

/-! Записка 50. Степень при присоединении поля с группой A₇ есть порядок подгруппы. -/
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

theorem composite_order {F : Type} [Field F] [Algebra F M]
    (V R : IntermediateField F M) [IsGalois F V] (π : A7 ≃* (V ≃ₐ[F] V)) :
    ∃ H : Subgroup A7, Module.finrank R (composite V R) = Nat.card H := by
  let T := composite V R
  letI : IsGalois R T := isGalois_composite V R
  obtain ⟨f,hf,_⟩ :=
    composite_restriction (toComposite V R) (composite_generated V R)
  let g := π.symm.toMonoidHom.comp f
  have hi : Function.Injective g := π.symm.injective.comp hf
  letI : Finite (T ≃ₐ[R] T) := Finite.of_injective g hi
  letI := IsGalois.finiteDimensional_of_finite R T
  refine ⟨g.range,?_⟩
  rw [← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv,IsGalois.card_aut_eq_finrank]

theorem subgroup_degree {V : IntermediateField K M} [IsGalois K V]
    (π : A7 ≃* (V ≃ₐ[K] V)) (hk : K ≤ E) :
    ∃ H : Subgroup A7, extensionDegree E (E ⊔ V.restrictScalars k) = Nat.card H := by
  simp only [degree_sup]
  exact composite_order V (extendScalars hk) π

variable {L : IntermediateField K M}

theorem smaller_inter (hi : E ⊓ L.restrictScalars k = K) (hk : K ≤ D) (he : D ≤ E) :
    D ⊓ L.restrictScalars k = K :=
  le_antisymm ((inf_le_inf_right _ he).trans hi.le) (le_inf hk (base_le L))

theorem same_degree [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (hk : K ≤ D) (he : D ≤ E)
    (hi : E ⊓ L.restrictScalars k = K) :
    extensionDegree D E = extensionDegree (D ⊔ L.restrictScalars k) (E ⊔ L.restrictScalars k) :=
  degree_cancel le_sup_left (sup_le_sup_right he _) he le_sup_left
    (full_degree ρ hk (smaller_inter hi hk he)) (full_degree ρ (hk.trans he) hi) Nat.card_pos

end Septic.Descent
