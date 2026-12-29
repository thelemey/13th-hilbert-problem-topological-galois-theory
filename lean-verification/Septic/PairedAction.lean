import Septic.JointCross
import Septic.Stage

/-! Записка 50. Согласование перестановок на двух семёрках после уменьшения базы. -/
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

def PairedAction (E : IntermediateField k M) (x t : Label → M) : Prop :=
  ∀ g : A7, ∃ σ : M ≃ₐ[E] M, (∀ i, σ (x i) = x (g • i)) ∧ ∀ i, σ (t i) = t (g • i)

theorem PairedAction.joint (h : PairedAction E x t) : JointAction k x t := by
  intro g
  obtain ⟨σ,hσ,hτ⟩ := h g
  exact ⟨σ.restrictScalars k,hσ,hτ⟩

theorem PairedAction.lower (h : PairedAction E x t) (hd : D ≤ E) : PairedAction D x t := by
  intro g
  obtain ⟨σ,hσ,hτ⟩ := h g
  let τ : M ≃ₐ[D] M :=
    AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun a => σ.commutes (inclusion hd a)
  exact ⟨τ,hσ,hτ⟩

theorem PairedAction.stable (h : PairedAction E x t)
    (hi : Function.Injective x) (ht : Function.Injective t)
    {T : IntermediateField E M} [Normal E T]
    (π : A7 ≃* (T ≃ₐ[E] T)) {X : Label → T} (hp : PermutesSeven π X)
    (he : ∀ i, (X i).val = x i) (g : A7) :
    ∃ σ : M ≃ₐ[E] M, (∀ z : T, (π g z).val = σ z) ∧
      ∀ z ∈ crossField k t, σ z ∈ crossField k t := by
  obtain ⟨σ,hσ,hτ⟩ := h g
  obtain ⟨l,hl⟩ := π.surjective (σ.restrictNormal T)
  have he' : l = g := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have hh := σ.restrictNormal_commutes T (X i)
    rw [← hl,hp] at hh
    apply hi
    change x (l • i) = x (g • i)
    exact (he _).symm.trans (hh.trans ((congrArg σ (he i)).trans (hσ i)))
  subst l
  refine ⟨σ,fun z => ?_,?_⟩
  · rw [hl]
    exact σ.restrictNormal_commutes T z
  let F := crossField k t
  have hc : F ≤ F.comap (σ.restrictScalars k).toAlgHom := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    change σ (normalized t i) ∈ F
    rw [map_normalized hτ]
    exact cross_mem k ht _ _ _ _
  exact fun _ hz => hc hz

end Septic.Descent
