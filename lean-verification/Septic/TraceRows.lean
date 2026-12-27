import Septic.VanishingRows

/-! Записка 45. Преобразование строк матрицы следов по значениям
функций в точках конечного слоя. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {n g : ℕ}
    {u : Fin n → M} {K : IntermediateField F M}

def rowFunction (c : Fin n → F) (u : Fin n → M) : M :=
  ∑ i, algebraMap F M (c i) * u i

theorem row_integral (hv : CurvePlace F v) (hu : ∀ i, v (u i) ≤ 1) (c : Fin n → F) :
    v (rowFunction c u) ≤ 1 :=
  v.map_sum_le fun i _ => by rw [map_mul]; exact mul_le_one₀ (hv.2 _) (WithZero.zero_le _) (hu i)

theorem row_small (hv : CurvePlace F v) (z : Fin n → F)
    (hu : ∀ i, v (u i-algebraMap F M (z i)) < 1)
    (c : Fin n → F) (hc : ∑ i, z i * c i = 0) : v (rowFunction c u) < 1 := by
  have he : rowFunction c u =
      ∑ i, algebraMap F M (c i) * (u i-algebraMap F M (z i)) := by
    simp only [mul_sub,sum_sub_distrib,← map_mul,← map_sum]
    rw [show ∑ i, c i*z i = 0 by simpa only [mul_comm] using hc,map_zero,sub_zero]
    rfl
  rw [he]
  refine v.map_sum_lt one_ne_zero fun i _ => ?_
  rw [map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_right (hv.2 _) (WithZero.zero_le _) (hu i)

theorem local_trace_smul (K : IntermediateField F M) (b : F) (a : M) :
    localTrace K (algebraMap F M b * a) = algebraMap F M b * localTrace K a := by
  rw [IsScalarTower.algebraMap_apply F K M b,← Algebra.smul_def,localTrace,
    map_smul,smul_eq_mul,map_mul]
  rfl

theorem local_trace_rows (Q : Matrix (Fin n) (Fin n) F) (K : IntermediateField F M)
    (u : Fin n → M) (i j : Fin n) :
    ((algebraMap F M).mapMatrix Q * traceArray K u) i j =
      localTrace K (rowFunction (Q i) u * u j) := by
  rw [Matrix.mul_apply,rowFunction,sum_mul]
  have he (f : Fin n → M) : localTrace K (∑ i, f i) = ∑ i, localTrace K (f i) := by
    simp only [localTrace,map_sum]
  rw [he]
  exact sum_congr rfl fun a _ => by rw [mul_assoc,local_trace_smul]; rfl

theorem det_row_change (hv : CurvePlace F v) {Q : Matrix (Fin n) (Fin n) F}
    (hq : Q.det ≠ 0) {A : Matrix (Fin n) (Fin n) M} (ha : A.det ≠ 0) :
    ((algebraMap F M).mapMatrix Q * A).det ≠ 0 ∧
    placeOrder v ((algebraMap F M).mapMatrix Q * A).det = placeOrder v A.det := by
  have hn := (map_ne_zero_iff _ (algebraMap F M).injective).mpr hq
  rw [Matrix.det_mul,← RingHom.map_det,order_mul _ hn ha,hv.constant_order,zero_add]
  exact ⟨mul_ne_zero hn ha,rfl⟩

end Septic
