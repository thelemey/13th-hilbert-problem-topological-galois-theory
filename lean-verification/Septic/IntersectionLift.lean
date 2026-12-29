import Septic.AmbientFixed
import Septic.CompositeCommute

/-! Записка 50. Сюръективность ограничения на конечное расширение Галуа при заданном пересечении. Надполе может быть трансцендентным. -/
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

variable [IsAlgClosed M] [CharZero M]

theorem intersection_lift {V : IntermediateField K M} [IsGalois K V] [FiniteDimensional K V]
    (he : K ≤ E) (hi : E ⊓ V.restrictScalars k = K) (g : V ≃ₐ[K] V) :
    ∃ σ : M ≃ₐ[K] M, (∀ x ∈ E, σ x = x) ∧ σ.restrictNormal V = g := by
  let f := AlgEquiv.restrictNormalHom (F := K) (K₁ := M) V
  let H := fixingSubgroup (extendScalars he)
  have ht : fixedField (H.map f) = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    have hu : z.val ∈ E := by
      apply fixed_over
      intro σ
      let φ := lowerAut he σ
      have hh : φ ∈ H := (mem_fixingSubgroup_iff _ _).mpr
        (fun x hx => σ.commutes (⟨x,hx⟩ : E))
      have hφ : φ.restrictNormal V z = z := (mem_fixedField_iff _ _).mp hz (f φ) ⟨φ,hh,rfl⟩
      have hc := φ.restrictNormal_commutes V z
      rw [hφ] at hc
      exact hc.symm
    have hk : z.val ∈ E ⊓ V.restrictScalars k := ⟨hu,z.property⟩
    rw [hi] at hk
    exact mem_bot.mpr ⟨⟨_,hk⟩,Subtype.ext rfl⟩
  have hs : H.map f = ⊤ := by
    rw [← fixingSubgroup_fixedField (H.map f),ht,fixingSubgroup_bot]
  obtain ⟨σ,hσ,hg⟩ : g ∈ H.map f := hs.symm ▸ Subgroup.mem_top g
  exact ⟨σ,(mem_fixingSubgroup_iff _ _).mp hσ,hg⟩

end Septic.Descent
