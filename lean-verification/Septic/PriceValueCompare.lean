import Septic.PriceValueRank
import Septic.PricePrimitiveValues
import Septic.TorusCompress
import Septic.CostCompare

/-! Записка 58. §4. Всякая согласованная функция с произвольными значениями получается из разделяющей алгебры над E. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 1200000
variable {k M G : Type} [Field k] [Field M] [Algebra k M] [Group G]
    {E L : IntermediateField k M} {π : (M ≃ₐ[E] M) → G} {u w : G → M}
open Polynomial Lagrange
variable [Fintype G]

omit [Fintype G] [Group G] in
theorem eval_mem (R : Subalgebra E (G → M)) (hw : w ∈ R) (P : Polynomial E) :
    (fun g => aeval (w g) P) ∈ R := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact R.add_mem hp hq
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
    exact R.mul_mem (R.algebraMap_mem a) (pow_mem hw n)

theorem aligned_mem [CharZero M] [IsAlgClosed M]
    (R : Subalgebra E (G → M)) (hw : w ∈ R) (hi : Function.Injective w)
    (ha : Aligned π w) (hu : Aligned π u) : u ∈ R := by
  obtain ⟨P,hP⟩ := over_field (C:=E) (interpolate univ w u)
    (fun j => ⟨⟨_,ha.coeff hu hi j⟩,rfl⟩)
  have he : (fun g => aeval (w g) P) = u := by
    funext g
    simp only [← eval_map_algebraMap,hP,eval_interpolate_at_node u hi.injOn (mem_univ g)]
  exact he ▸ eval_mem R hw P

theorem model_size [CharZero M] [IsAlgClosed M]
    (hs : Distinguishes (modelOver L π).val) :
    FiniteDimensional (L.comap E.val) (modelOver L π) ∧
    finrank (L.comap E.val) (modelOver L π) ≤ Fintype.card G := by
  letI : CharZero (L.comap E.val) :=
    (RingHom.charZero_iff (algebraMap (L.comap E.val) M).injective).mpr inferInstance
  letI : Infinite (L.comap E.val) := Infinite.of_injective _ (Nat.cast_injective (R:=(L.comap E.val)))
  obtain ⟨w,hw,hi⟩ := primitive_values _ hs
  exact value_rank hw hi

theorem value_split [CharZero M] [IsAlgClosed M]
    (hs : Distinguishes (modelOver L π).val) :
    Function.Bijective (evaluate M (modelOver L π).val) := by
  let R := modelOver L π
  obtain ⟨hf,hr⟩ := model_size hs
  let f := evaluate M R.val
  have ha : Distinguishes f := by
    intro i j hij
    obtain ⟨a,ha⟩ := hs i j hij
    obtain ⟨b,hb⟩ := evaluate_mem (C:=M) R.val a
    exact ⟨b,by rw [show f b = _ from hb];exact ha⟩
  have hu : finrank M (M ⊗[L.comap E.val] R) ≤ Fintype.card G := by
    rw [model_rank]
    exact hr
  exact ⟨separation_injective f ha hu,finite_interpolation f ha⟩

end Septic.Price
