import Septic.CurveIndexSurfaceRows
import Septic.CurveIndexSurfaceImage

/-! Записка 04. §7. Степень 24 над полем корней после расширения констант. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix IntermediateField MvPolynomial Cost Motions
open scoped Classical Matrix
variable {k M : Type} [Field k] [Field M] [Algebra k M] {q : k}
    {A : Fin 7 × Option (Option (Fin 7)) → M} {V : Matrix (Fin 7) (Fin 7) k}
    {x : Fin 7 → M}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]
    [CharZero k] [CharZero M] [IsAlgClosed M] [IsAlgClosed F]

omit [CharZero M] in
theorem rows_solution (hi : AlgebraicIndependent k A)
    (hv : IsUnit V.det) (q : k) :
    ∃ z, z ∈ coneSolutions 4 (chartForms V q) (threeRows A) none := by
  obtain ⟨_,hc⟩ := rows_count hi hv q
  exact Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp
    (show 0 < Nat.card (coneSolutions 4 (chartForms V q) (threeRows A) none) by omega)).1

theorem affine_degree (hi : AlgebraicIndependent k A)
    (hv : IsUnit V.det) (hq : Transcendental F q)
    (hx : x ∈ coneSolutions 4 (chartForms V q) (threeRows A) none) :
    let D := geometricBase F k (threeRows A)
    FiniteDimensional D (adjoin D (Set.range x)) ∧
    Module.finrank D (adjoin D (Set.range x)) = 24 := by
  obtain ⟨h,hj,hz⟩ := hx
  have hr := Meets.cone_rank (m:=4) (r:=3) h hj hz (rows_independent hi)
  have he := Meets.geometric_length (m:=4) (r:=3) h hj hz (rows_independent hi)
    (fun D hD => by
      letI : CharZero D := charZero_of_injective_algebraMap (algebraMap k D).injective
      exact surface_prime D) (chart_rank hq hv hr.ge)
  rwa [(rows_count hi hv q).2] at he

end Septic.CurveIndex
