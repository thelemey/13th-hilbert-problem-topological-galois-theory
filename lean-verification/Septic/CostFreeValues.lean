import Septic.CostValueRank
import Mathlib.GroupTheory.Rank
import Mathlib.LinearAlgebra.FreeModule.PID

/-! Записка 60. §3. Базис свободной абелевой группы значений даёт систему образующих. -/
namespace Septic.Cost
open Finset Torus Module
open scoped Classical
variable {k D : Type} [Field k] [Field D] [Algebra k D] {V : ValuationSubring D}
    {H : Subgroup V.ValueGroupˣ} {n : ℕ}

theorem rank_of_basis {Γ : Type} [CommGroup Γ] [Group.FG Γ]
    (b : Basis (Fin n) ℤ (Additive Γ)) : Group.rank Γ ≤ n := by
  let S := univ.image fun i => (b i).toMul
  have hs : Subgroup.closure (S : Set Γ) = ⊤ := by
    apply Subgroup.toAddSubgroup.injective
    rw [Subgroup.toAddSubgroup_closure,OrderIso.map_top,← Submodule.span_int_eq_addSubgroupClosure]
    have he : Additive.toMul ⁻¹' (S : Set Γ) = Set.range b := by
      ext t
      simp [S]
    rw [he,b.span_eq]
    rfl
  exact (Group.rank_le hs).trans (card_image_le.trans (by simp))

theorem free_values (hc : ConstantUnits k V) (H : Subgroup V.ValueGroupˣ)
    [Group.FG H] : (Group.rank H : Cardinal) ≤ Algebra.trdeg k D := by
  let b := finBasis ℤ (Additive H)
  exact (Nat.cast_le.mpr (rank_of_basis b)).trans
    (independent_values_bound hc (fun i => (b i).toMul) b.linearIndependent)

end Septic.Cost
