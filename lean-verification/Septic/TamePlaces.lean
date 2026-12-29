import Septic.NinetyValue

/-! Записка 52. Действие автоморфизмов на местах. Стабилизатор сохраняет значения функций. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
open MulAction
variable {D : IntermediateField k M} {π : M}

scoped instance onPlaces (D : IntermediateField k M) : MulAction (M ≃ₐ[D] M) (Place k M) where
  smul g w := ⟨w.val.comap g.symm.toAlgHom.toRingHom,
    w.property.1.comp g.symm.surjective,fun a => by
      change w.val (g.symm (algebraMap k M a)) ≤ 1
      rw [show g.symm (algebraMap k M a) = algebraMap k M a from
        g.symm.commutes (⟨_,D.algebraMap_mem a⟩ : D)]
      exact w.property.2 a⟩
  one_smul w := rfl
  mul_smul _ _ _ := rfl

theorem action_value (g : M ≃ₐ[D] M) (w : Place k M) (x : M) :
    (g • w).val x = w.val (g.symm x) := rfl

abbrev inertia (D : IntermediateField k M) (w : Place k M) :=
  stabilizer (M ≃ₐ[D] M) w

variable (g : inertia D w)

theorem invariant (x : M) : w.val (g.val x) = w.val x := by
  have hh : g.val⁻¹ • w = w := mem_stabilizer_iff.mp ((inertia D w).inv_mem g.property)
  exact congrArg (fun q : Place k M => q.val x) hh

theorem same_value (h : Value w x a) : Value w (g.val x) a := by
  have he : g.val (algebraMap k M a) = algebraMap k M a :=
    g.val.commutes (⟨_,D.algebraMap_mem a⟩ : D)
  rw [value_iff,← he,← map_sub,invariant]
  exact value_iff.mp h

end Septic.Ninety
