import Septic.TorusGenericLift

/-! Записка 57. §5. Между двумя системами независимых корней переносится весь список чисел аргументов. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}

variable {M : Type} [Field M] [Algebra k M] [IsAlgClosed M] {z : Fin n → M}

theorem Route.independent (W : Weight n) (hr : Route (W.base k x) E u)
    (hi : AlgebraicIndependent k x) (hj : AlgebraicIndependent k z)
    (hx : ∀ i, x i ∈ E) :
    ∃ B, Route (W.base k z) B u ∧ ∀ i, z i ∈ B := by
  obtain ⟨j,hj⟩ := hr.extend_independent hi hj (W.base_le k x) hx
  let a (i) : E := ⟨x i,hx i⟩
  have he : restrict hr.le = W.base k a := by
    apply lift_injective E
    rw [lift_restrict]
    change W.base k x = (W.base k a).map E.val
    rw [W.base_map]
    rfl
  have ht := (hr.within le_rfl).map j
  rw [he,W.base_map,show j ∘ a = z from funext hj] at ht
  exact ⟨_,ht,fun i => ⟨a i,(mem_restrict _ _).mpr (hx i),hj i⟩⟩

end Septic.Torus
