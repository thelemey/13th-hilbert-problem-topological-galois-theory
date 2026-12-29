import Septic.TorusFlips

/-! Записка 57. §2. Поле радикалов над полем квадратов и автоморфизмы, реализующие любую смену знаков. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)

abbrev radicals (k : Type) [Field k] [Algebra k Ω] (x y : Fin n → Ω) :=
  generated (generated k x) y

include hy in
theorem radical_eq (k : Type) [Field k] [Algebra k Ω] :
    (radicals k x y).restrictScalars k = generated k y := by
  rw [radicals,generated,restrictScalars_adjoin_eq_sup]
  apply sup_eq_right.mpr
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  rw [← hy]
  exact pow_mem (subset_adjoin k _ (Set.mem_range_self i)) _

theorem inside_top (k : Type) [Field k] [Algebra k Ω] (y : Fin n → Ω) :
    generated k (inside k y) = ⊤ := by
  apply lift_injective (generated k y)
  rw [lift_adjoin,lift_top,← Set.range_comp]
  rfl

include hy in
theorem radical_top (k : Type) [Field k] [Algebra k Ω] :
    generated k (inside (generated k x) y) = ⊤ := by
  let L := radicals k x y
  have he : L.restrictScalars k = generated k y := radical_eq hy k
  apply lift_injective (L.restrictScalars k)
  rw [lift_adjoin,lift_top,← Set.range_comp]
  exact he.symm

theorem fix_base {σ : Ω ≃ₐ[k] Ω} (hs : ∀ i, σ (x i) = x i) (a : generated k x) :
    σ a.val = a.val := by
  let j := (generated k x).val
  have hh : σ.toAlgHom.comp j = j := by
    apply adjoin_algHom_ext k
    rintro _ ⟨i,rfl⟩
    exact hs i
  exact DFunLike.congr_fun hh a

variable [CharZero Ω]
include hi hy

theorem realize (e : Bits n) :
    let F := generated k x
    let L := radicals k x y
    ∃ σ : L ≃ₐ[F] L, ∀ i, σ (inside F y i) = signed (e i) (inside F y i) := by
  intro F L
  let X := algebraMap F L ∘ inside k x
  let Y := inside F y
  have hh : AlgebraicIndependent k X := AlgebraicIndependent.of_comp (L.val.restrictScalars k) hi
  have hr (i) : Y i ^ 2 = X i := Subtype.ext (hy i)
  obtain ⟨σ,hσ⟩ := flips_top hh hr (radical_top hy k) e
  have hf (a : F) : σ (algebraMap F L a) = algebraMap F L a := by
    let j := IsScalarTower.toAlgHom k F L
    have hu : σ.toAlgHom.comp j = j := by
      apply adjoin_algHom_ext k
      rintro _ ⟨i,rfl⟩
      change σ (X i) = X i
      rw [← hr,map_pow,hσ]
      exact twist_sq e Y i
    exact DFunLike.congr_fun hu a
  exact ⟨AlgEquiv.ofRingEquiv (f:=σ.toRingEquiv) hf,hσ⟩

end Septic.Torus
