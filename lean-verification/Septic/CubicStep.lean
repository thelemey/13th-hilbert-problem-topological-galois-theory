import Septic.TwoParameters
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-! Записка 41, §§8–9. Любая моническая кубика задаёт допустимый
шаг. После сдвига остаются два параметра даже у кубики с
алгебраически независимыми коэффициентами. -/
namespace Septic
open Module IntermediateField Polynomial
open scoped IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {E : IntermediateField k Ω} {z : Ω}

theorem depressed_algebraic {F : Type} [Field F] [Algebra F Ω] (u v : F)
    (h : z^3 + algebraMap F Ω u*z + algebraMap F Ω v = 0) : IsAlgebraic F z := by
  let P := X^3 + C u * X + C v
  have hn : P.natDegree = 3 := by unfold P; compute_degree!
  have he : aeval z P = 0 := by
    simp only [P,map_add,map_mul,map_pow,aeval_X,aeval_C]
    exact h
  exact ⟨P,fun hz => by simp [hz] at hn,he⟩

theorem depressed_step (p q : E) (h : z^3 + (p : Ω)*z + (q : Ω) = 0) :
    Step E (E⟮z⟯.restrictScalars k) := by
  let F := IntermediateField.adjoin k (Set.range ![p,q])
  let u : F := ⟨p,subset_adjoin k _ (Set.mem_range_self (f := ![p,q]) 0)⟩
  let v : F := ⟨q,subset_adjoin k _ (Set.mem_range_self (f := ![p,q]) 1)⟩
  apply step_iff_two_parameters.mpr
  exact ⟨![p,q],z,depressed_algebraic u v h,rfl⟩

theorem cubic_bound {E : Type} [Field E] [Algebra E Ω] (a b c : E)
    (h : z^3 + algebraMap E Ω a*z^2 + algebraMap E Ω b*z + algebraMap E Ω c = 0) :
    IsIntegral E z ∧ finrank E E⟮z⟯ ≤ 3 := by
  let P := X^3 + C a * X^2 + C b * X + C c
  have hd : P.natDegree = 3 := by unfold P; compute_degree!
  have hn : P ≠ 0 := by intro he; simp [he] at hd
  have he : aeval z P = 0 := by
    simp only [P,map_add,map_mul,map_pow,aeval_X,aeval_C]
    exact h
  have hi : IsIntegral E z := (show IsAlgebraic E z from ⟨P,hn,he⟩).isIntegral
  rw [IntermediateField.adjoin.finrank hi]
  exact ⟨hi,(natDegree_le_of_dvd (minpoly.dvd E z he) hn).trans_eq hd⟩

theorem cubic_step [CharZero Ω] (a b c : E)
    (h : z^3 + (a : Ω)*z^2 + (b : Ω)*z + (c : Ω) = 0) :
    Step E (E⟮z⟯.restrictScalars k) := by
  let u := a/3
  let p := b-3*u^2
  let q := c-u*b+2*u^3
  have he : (z+(u : Ω))^3 + (p : Ω)*(z+(u : Ω)) + (q : Ω) = 0 := by
    change (z+E.val u)^3 + E.val p*(z+E.val u) + E.val q = 0
    simp only [p,q,u,map_sub,map_add,map_mul,map_div₀,map_pow,map_ofNat]
    change z^3 + E.val a*z^2 + E.val b*z + E.val c = 0 at h
    linear_combination h
  have ha : E⟮z+(u : Ω)⟯ = E⟮z⟯ := by
    apply le_antisymm
    · exact adjoin_simple_le_iff.mpr (E⟮z⟯.add_mem (mem_adjoin_simple_self E z)
        (E⟮z⟯.algebraMap_mem u))
    · apply adjoin_simple_le_iff.mpr
      let F := E⟮z+(u : Ω)⟯
      have hh := F.sub_mem (mem_adjoin_simple_self E (z+(u : Ω))) (F.algebraMap_mem u)
      change z+(u : Ω)-(u : Ω) ∈ F at hh
      rw [add_sub_cancel_right] at hh
      exact hh
  have hs := depressed_step p q he
  rwa [ha] at hs

theorem quadratic_step [CharZero Ω] (a b : E)
    (h : z^2 + (a : Ω)*z + (b : Ω) = 0) :
    Step E (E⟮z⟯.restrictScalars k) := by
  apply cubic_step a b 0
  change z^3 + (a : Ω)*z^2 + (b : Ω)*z + (0 : Ω) = 0
  linear_combination z*h

end Septic
