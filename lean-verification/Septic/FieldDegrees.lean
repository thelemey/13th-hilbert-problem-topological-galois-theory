import Septic.CoordinateField

/-! Записка 50. Степени промежуточных полей без неявного выбора вложений. -/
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

noncomputable def extensionDegree (E D : IntermediateField k M) : ℕ :=
  finrank E (adjoin E (D : Set M))

theorem degree_base (E D : IntermediateField k M) :
    (adjoin E (D : Set M)).restrictScalars k = E ⊔ D := by
  rw [restrictScalars_adjoin_eq_sup,adjoin_self]

theorem degree_eq (h : E ≤ D) : extensionDegree E D = finrank E (extendScalars h) := by
  have he : adjoin E (D : Set M) = extendScalars h := by
    apply restrictScalars_injective k
    rw [degree_base,sup_eq_right.mpr h,extendScalars_restrictScalars]
  rw [extensionDegree,he]

theorem degree_mul (h : K ≤ E) (g : E ≤ D) :
    extensionDegree K E * extensionDegree E D = extensionDegree K D := by
  rw [degree_eq h,degree_eq g,degree_eq (h.trans g)]
  letI : Algebra K E := (inclusion h).toAlgebra
  letI : Algebra K D := (inclusion (h.trans g)).toAlgebra
  letI : Algebra E D := (inclusion g).toAlgebra
  letI : IsScalarTower K E D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact finrank_mul_finrank K E D

theorem degree_restrict (F : IntermediateField E M) :
    extensionDegree E (F.restrictScalars k) = finrank E F := by
  have hl : E ≤ F.restrictScalars k := fun x hx => F.algebraMap_mem (⟨x,hx⟩ : E)
  rw [degree_eq hl]
  rfl

theorem degree_sup (E D : IntermediateField k M) :
    extensionDegree E (E ⊔ D) = extensionDegree E D := by
  conv_lhs => rw [← degree_base,degree_restrict]
  rfl

noncomputable abbrev enlarge (E : IntermediateField k M) (p : M) := E⟮p⟯.restrictScalars k

theorem le_enlarge (E : IntermediateField k M) (p : M) : E ≤ enlarge E p :=
  fun x hx => E⟮p⟯.algebraMap_mem (⟨x,hx⟩ : E)

theorem mem_enlarge (E : IntermediateField k M) (p : M) : p ∈ enlarge E p :=
  mem_adjoin_simple_self E p

theorem enlarge_le (h : E ≤ D) (hp : p ∈ D) : enlarge E p ≤ D := by
  rw [enlarge,restrictScalars_adjoin_eq_sup]
  exact sup_le h (adjoin_simple_le_iff.mpr hp)

end Septic.Descent
