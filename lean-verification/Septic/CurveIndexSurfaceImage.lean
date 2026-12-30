import Septic.CurveIndexSurfaceForms
import Septic.MotionsImageDimension

/-! Записка 04. §7. Три независимые координаты точки и одна координата базы. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix IntermediateField MvPolynomial
open scoped Classical Matrix
variable {k M I : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [DecidableEq I]
    {z : I → M} {q : k} {V : Matrix I I k}
open Cardinal Motions
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]

theorem chart_rank {r : ℕ} (ht : Transcendental F q) (hv : IsUnit V.det)
    (hz : (r : Cardinal) ≤ Algebra.trdeg k (adjoin k (Set.range z))) :
    (r : Cardinal) + 1 ≤ imageDimension F (fun p => aeval z (chartForms V q p)) none := by
  let y := changeMatrix M V *ᵥ z
  have hh : #(Fin r) ≤ Algebra.trdeg k (adjoin k (Set.range y)) := by
    rw [mk_fin]
    exact hz.trans (trdeg_le_of_injective (inclusion (chart_generated V hv z))
      (inclusion (chart_generated V hv z)).injective)
  obtain ⟨e,he⟩ := select_coordinates hh
  have hq : AlgebraicIndependent F (fun _ : Unit => q) :=
    algebraicIndependent_unique_type_iff.mpr ht
  let a := Sum.elim (y ∘ e) (fun _ : Unit => algebraMap k M q)
  have ha : AlgebraicIndependent F a := hq.sumElim_comp he
  let v := affineCoordinates (changeMatrix M V) (algebraMap k M q) z
  let D := adjoin F (Set.range (fun p => v p / v none))
  have hm (p) : v p ∈ D := by
    have hu : v p / v none ∈ D := subset_adjoin _ _ (Set.mem_range_self p)
    rwa [show v none = 1 from rfl,div_one] at hu
  have hi (i) : a i ∈ D := by
    cases i with
    | inl l => exact hm (some (some (e l)))
    | inr _ => exact hm (some none)
  let b (i) : D := ⟨_,hi i⟩
  have hb : AlgebraicIndependent F b := AlgebraicIndependent.of_comp D.val ha
  have hl := hb.cardinalMk_le_trdeg
  rw [chart_eval]
  simpa only [mk_sum,lift_id,mk_fin,mk_unit] using hl

end Septic.CurveIndex
