import Septic.TorusWeight
import Mathlib.LinearAlgebra.Lagrange

/-! Записка 57. §4. Полиномиальное восстановление упорядоченных корней с коэффициентами, неподвижными при всех допустимых перестановках. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}

open Polynomial Lagrange

theorem interpolate_fixed (hi : Function.Injective y)
    (f : Ω →+* Ω) (e : Equiv.Perm (Fin n))
    (hf : ∀ i, f (x i) = x (e i)) (hg : ∀ i, f (y i) = y (e i)) :
    (interpolate univ y x).map f = interpolate univ y x := by
  refine eq_interpolate_of_eval_eq x hi.injOn
    (degree_map_le.trans_lt (degree_interpolate_lt x hi.injOn)) ?_
  intro j _
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [← hg,eval_map,eval₂_at_apply,eval_interpolate_at_node x hi.injOn (mem_univ i),hf]

theorem interpolate_coeff (hi : Function.Injective y)
    (f : Ω →+* Ω) (e : Equiv.Perm (Fin n))
    (hf : ∀ i, f (x i) = x (e i)) (hg : ∀ i, f (y i) = y (e i)) (j : ℕ) :
    f ((interpolate univ y x).coeff j) = (interpolate univ y x).coeff j := by
  rw [← coeff_map,interpolate_fixed hi f e hf hg]

end Septic.Torus
