import Septic.PushPair
import Septic.PlaceValue

/-! Записка 49, §7. Совместные данные для произвольного вложения полей кривых. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {x : M}
    {K N : Type} [Field K] [Field N] [Algebra F K] [Algebra F N]
    {j : M →ₐ[F] K} {i : K →ₐ[F] N}

structure Transfer (j : M →ₐ[F] K) where
  lower : Place F K → Place F M
  lies : ∀ w, OverValuation (lower w).val (w.val.comap j.toRingHom)
  push : Pic0 F K →+ Pic0 F M
  pair : ∀ a b, push (pairClass a b) = pairClass (lower a) (lower b)
  pull : Pic0 F M →+ Pic0 F K
  degree : ℕ
  positive : 0 < degree
  formula : ∀ z, push (pull z) = degree • z

noncomputable def transfer [CharZero M] [CharZero K] [IsAlgClosed F]
    (h : CurveField F M) (hK : CurveField F K) (j : M →ₐ[F] K) : Transfer j := by
  letI : Algebra M K := j.toRingHom.toAlgebra
  letI : IsScalarTower F M K := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  letI := finite_curve_extension h hK
  let c := (cover_exists h hK).some
  exact ⟨c.lowerPlace,fun w => (c.under _ w.property).2,c.push hK,c.push_pair hK,
    c.pull,finrank M K,finrank_pos,c.push_pull hK⟩

namespace Transfer
variable (c : Transfer j)

theorem value (w : Place F K) (a : F) :
    Value (c.lower w) x a ↔ Value w (j x) a := by
  rw [value_iff,value_iff,← j.commutes a,← map_sub]
  exact ⟨(c.lies w).small _,fun h => (c.lies w).reflect_lt h⟩

theorem over_eq {w : Place F K} (u : Place F M)
    (hu : OverValuation u.val (w.val.comap j.toRingHom)) : c.lower w = u :=
  Subtype.ext (normalized_unique (c.lower w).property.1 u.property.1
    fun t ht => hu.reflect ((c.lies w).integral t ht))

theorem lower_comp (b : Transfer i) (d : Transfer (i.comp j)) (w : Place F N) :
    d.lower w = c.lower (b.lower w) := by
  apply d.over_eq
  exact ⟨fun a h => (b.lies w).integral (j a) ((c.lies (b.lower w)).integral a h),
    fun a h => (b.lies w).small (j a) ((c.lies (b.lower w)).small a h)⟩

end Transfer

end Septic.Pic
