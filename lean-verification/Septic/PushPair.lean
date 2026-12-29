import Septic.PlaceClass

/-! Записка 49, §7. Прямой образ разности мест. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {x : M}
    {K N : Type} [Field K] [Field N] [Algebra F K] [Algebra F N]
    {j : M →ₐ[F] K} {i : K →ₐ[F] N}

namespace Cover
variable [Algebra M K] (c : Cover F M K)

noncomputable def lowerPlace (w : Place F K) : Place F M :=
  ⟨c.lower w.val,(c.under _ w.property).1⟩

theorem atom_sum (w : Place F K) (hv : CurvePlace F v) :
    ∑ u ∈ c.fiber v, atom w u = atom (c.lowerPlace w) v := by
  have he : w.val ∈ c.fiber v ↔ v = c.lower w.val :=
    ⟨fun h => (c.lower_eq hv h).symm,fun h => h.symm ▸ c.lies_over w.property⟩
  simp [atom,he,lowerPlace]

theorem push_pairDiv (a b : Place F K) :
    c.pushDiv (pairDiv a b) = pairDiv (c.lowerPlace a) (c.lowerPlace b) := by
  apply Subtype.ext
  funext v
  change c.pushAt (pairDiv a b) v = atom (c.lowerPlace a) v - atom (c.lowerPlace b) v
  rw [pushAt]
  split
  · rename_i hv
    change ∑ w ∈ c.fiber v, (atom a w - atom b w) = _
    rw [sum_sub_distrib,c.atom_sum a hv,c.atom_sum b hv]
  rename_i hv
  have hn (a : Place F K) : v ≠ (c.lowerPlace a).val := fun he =>
    hv (he.symm ▸ (c.lowerPlace a).property)
  simp [atom,hn]

theorem push_pair [IsScalarTower F M K] [FiniteDimensional M K]
    [CharZero M] [CharZero K] [IsAlgClosed F] (hK : CurveField F K)
    (a b : Place F K) :
    c.push hK (pairClass a b) = pairClass (c.lowerPlace a) (c.lowerPlace b) := by
  change QuotientAddGroup.mk' (principal F M) (c.pushDiv (pairDiv a b)) = _
  rw [push_pairDiv,pairClass]

end Cover

end Septic.Pic
