import Septic.WildExponents

/-! Записка 56. §3. Явное соотношение между параметрами и производная по обратному корню. -/
namespace Septic.Wild
open Finset Module Frobenius KaehlerDifferential
open scoped Classical KaehlerDifferential WithZero
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] [IsAlgClosed k]
    [CharP K 17] [CharP L 17] [FiniteDimensional K L] [IsGalois K L]
    (h : CurveField k K) (H : CurveField k L)
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
variable {v : Valuation K ℤᵐ⁰} {w : Valuation L ℤᵐ⁰}
    {d : Derivation k K K} {δ : Derivation k L L} {ω : Ω[K⁄k]}
open scoped IntermediateField
variable {b : K} {z : L}
    (hz : z^17-z = algebraMap K L b) (hg : K⟮z⟯ = ⊤)

omit [CharP K 17] [CharP L 17] [IsAlgClosed k] [IsGalois K L] [FiniteDimensional K L] in
include hz in
theorem parameter_formula (hn : z ≠ 0) :
    (algebraMap K L b)⁻¹ = (z⁻¹)^17 / (1 - (z⁻¹)^16) := by
  rw [← hz,inv_pow,inv_pow,div_eq_mul_inv,← mul_inv]
  congr 1
  field_simp

omit [CharP K 17] [IsAlgClosed k] [IsGalois K L] [IsScalarTower k K L] in
include hz hg in
theorem parameter_derivative (hv : CurvePlace k v) (hw : CurvePlace k w)
    (ha : AbovePlace v w) (hb : placeOrder v b = -1) (hδ : δ z⁻¹ = 1) :
    UniformizerAt v b⁻¹ ∧ UniformizerAt w z⁻¹ ∧
      placeOrder w (δ (algebraMap K L b⁻¹)) = 32 := by
  obtain ⟨he,hz',_⟩ := step_ramified hz hg hv hw ha (Or.inl hb)
  rw [hb] at hz'
  have hn : b ≠ 0 := by rintro rfl;simp [placeOrder] at hb
  have hn' : z ≠ 0 := by rintro rfl;simp [placeOrder] at hz'
  have hj : algebraMap K L b ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hn
  refine ⟨⟨inv_ne_zero hn,by rw [inv_order,hb];decide⟩,
    ⟨inv_ne_zero hn',by rw [inv_order,hz'];decide⟩,?_⟩
  have hd : δ z = -(z^2) := by
    rw [δ.leibniz_inv,smul_eq_mul] at hδ
    calc
      δ z = -(z^2) * (-(z⁻¹ ^ 2) * δ z) := by field_simp
      _ = _ := by rw [hδ,mul_one]
  have hh : δ (algebraMap K L b) = z^2 := by rw [← hz,map_sub,derivative_power,hd];ring
  rw [map_inv₀,δ.leibniz_inv,smul_eq_mul,hh,neg_mul,placeOrder,w.map_neg,← placeOrder,
    order_mul w (pow_ne_zero _ (inv_ne_zero hj)) (pow_ne_zero _ hn'),order_square w (inv_ne_zero hj),
    order_square w hn',inv_order,ha.order hv hn,hz',he,hb]
  decide

end Septic.Wild
