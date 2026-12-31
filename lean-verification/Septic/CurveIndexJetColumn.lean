import Septic.MotionsRankBertini

/-! Записка 04. §7, лемма 4. Универсальная инцидентность. Формула исключённого столбца. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions
open scoped Classical IntermediateField TensorProduct
variable {k E M J I : Type} [Field k] [Field E] [Field M] [Algebra k E] [Algebra E M]
    [Algebra k M] [IsScalarTower k E M] [Fintype I] [Fintype J]
    {A : I × J → M} {b : J} {v : J → E}

noncomputable def solvedColumn (I : Type) (v : J → E) (b : J) (i : I) :
    MvPolynomial (I × {j : J // j ≠ b}) E :=
  -(∑ j, X (i,j) * C (v j.val / v b))

omit [Fintype I] [Algebra k E] [Algebra k M] [IsScalarTower k E M] in
theorem solved_iff (hb : v b ≠ 0) :
    Through A v ↔ ∀ i, A (i,b) = aeval (offColumn A b) (solvedColumn I v b i) := by
  apply forall_congr' fun i => ?_
  have hn := (map_ne_zero (algebraMap E M)).mpr hb
  have he : (∑ j, A (i,j) * algebraMap E M (v j)) =
      A (i,b) * algebraMap E M (v b) +
        ∑ j : {j : J // j ≠ b}, A (i,j.val) * algebraMap E M (v j.val) := by
    rw [← add_sum_erase _ _ (mem_univ b)]
    congr 1
    exact sum_subtype _ (p:=fun j => j ≠ b) (fun j => by simp) _
  rw [he,← eq_neg_iff_add_eq_zero]
  conv_rhs => rw [← mul_left_inj' hn]
  simp only [solvedColumn,map_neg,map_sum,map_mul,aeval_X,aeval_C,map_div₀,neg_mul,
    sum_mul,mul_assoc,div_mul_cancel₀ _ hn,offColumn]

end Septic.CurveIndex
