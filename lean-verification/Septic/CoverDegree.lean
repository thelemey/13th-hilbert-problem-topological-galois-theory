import Septic.RegularLift

/-! Записка 49, §7. Степень композиции и локальная кратность отображения кривых. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}
    {K : Type} [Field K] [Algebra M K]
    {w : Valuation K ℤᵐ⁰}

open Module

theorem parameter_degree_mul (F : Type) [Field F] [Algebra F M] [Algebra F K]
    [IsScalarTower F M K] (x : M) :
    finrank F⟮algebraMap M K x⟯ K = finrank F⟮x⟯ M * finrank M K := by
  let j := IsScalarTower.toAlgHom F M K
  let B := F⟮x⟯
  have he : B.map j = F⟮algebraMap M K x⟯ := by
    unfold B
    rw [adjoin_map,Set.image_singleton]
    rfl
  rw [← he,finrank_mul_finrank]
  exact (Algebra.finrank_eq_of_equiv_equiv (equivMap B j).toRingEquiv (RingEquiv.refl K)
    (by ext; rfl)).symm

def AbovePlace (v : Valuation M ℤᵐ⁰) (w : Valuation K ℤᵐ⁰) : Prop :=
  OverValuation v (w.comap (algebraMap M K))

noncomputable def ramIndex (v : Valuation M ℤᵐ⁰) (w : Valuation K ℤᵐ⁰) : ℤ :=
  placeOrder w (algebraMap M K (localParameter v))

theorem AbovePlace.pos (hv : CurvePlace F v) (hw : AbovePlace v w) : 0 < ramIndex v w := by
  have ht := hv.parameter
  exact (order_pos _ ((map_ne_zero_iff _ (algebraMap M K).injective).mpr ht.1)).mpr
    ((show OverValuation v (w.comap (algebraMap M K)) from hw).small _ ht.small)

theorem AbovePlace.order (hv : CurvePlace F v) (hw : AbovePlace v w) (ha : a ≠ 0) :
    placeOrder w (algebraMap M K a) = ramIndex v w * placeOrder v a :=
  order_scale (w := w.comap (algebraMap M K)) (show OverValuation v (w.comap (algebraMap M K)) from hw).integral hv.parameter.1 hv.parameter.2 ha

theorem AbovePlace.unique {v' : Valuation M ℤᵐ⁰} (hv : CurvePlace F v) (hv' : CurvePlace F v')
    (hw : AbovePlace v w) (hw' : AbovePlace v' w) : v = v' :=
  normalized_unique hv.1 hv'.1 (fun t ht => (show OverValuation v' (w.comap (algebraMap M K)) from hw').reflect ((show OverValuation v (w.comap (algebraMap M K)) from hw).integral t ht))

end Septic
