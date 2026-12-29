import Septic.FrobeniusLocal
import Septic.DifferentialOrder

/-! Записка 54. §4. Формула порядка дифференциала при кратности, обратимой в поле вычетов. -/
namespace Septic.Frobenius
open Finset Polynomial IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [IsAlgClosed F] [Field M] [CharP M 17] [Algebra F M]
    {x : M} {v : Valuation M ℤᵐ⁰}
variable {d : Derivation F M M} {π : M}

variable (h : CurveField F M) (hv : CurvePlace F v)
    (hp : UniformizerAt v π) (hd : d ≠ 0)
include h hv hp hd

theorem derivative_unit {u : M} {n : ℤ} (hu : v u = 1) (hn : (n : M) ≠ 0) :
    v (π*d u + (u*(n:M))*d π) = v (d π) := by
  have hh := derivative_ne h hd (uniformizer_outside F hp)
  have h₀ : 0 < v (d π) := lt_of_le_of_ne (WithZero.zero_le _) (val_ne_zero v hh).symm
  have hc : v (n:M) = 1 := by
    apply val_one_of_order hn
    simpa only [map_intCast] using hv.constant_order (n:F)
  have he : v (u*(n:M)*d π) = v (d π) := by rw [map_mul,map_mul,hc,hu,one_mul,one_mul]
  have ht : v (π*d u) < v (d π) := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (local_bound h hv hp d hu.le)
      (WithZero.zero_le _)).trans_lt (mul_lt_of_lt_one_left h₀ hp.small)
  refine Eq.trans ?_ he
  apply v.map_eq_of_sub_lt
  rw [add_sub_cancel_right,he]
  exact ht

theorem tame_order (hx : (placeOrder v x : M) ≠ 0) :
    placeOrder v (d x) - placeOrder v (d π) = placeOrder v x - 1 := by
  have hn : x ≠ 0 := by rintro rfl; simp [placeOrder] at hx
  obtain ⟨u,hu,he⟩ := uniformizer_factor hp hn
  have hh := derivative_unit h hv hp hd hu hx
  have hz : π*d u + u*(placeOrder v x : M)*d π ≠ 0 := fun h₀ =>
    val_ne_zero v (derivative_ne h hd (uniformizer_outside F hp)) (hh.symm.trans (by rw [h₀,map_zero]))
  have he' : placeOrder v (π*d u + u*(placeOrder v x : M)*d π) = placeOrder v (d π) := by
    rw [placeOrder,hh,placeOrder]
  conv_lhs => lhs; rw [he,derivative_factor d hp.1,order_mul v (zpow_ne_zero _ hp.1) hz,
    he',order_zpow,hp.2]
  ring

end Septic.Frobenius
