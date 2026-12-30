import Septic.PriceCommonZero

/-! Записка 58. §5. Порождающая пара для серии степени не более двух. -/
namespace Septic.Price
open Finset Module
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
open IntermediateField
open scoped IntermediateField
variable {b : D} {w : Point k D}
variable [CharZero D] [IsAlgClosed k]

omit [CharZero D] [IsAlgClosed k] in
theorem value_at_nonzero (ha : a ∈ divisorSpace k f) (hn : a ≠ 0)
    (hw : zeros f a w = 0) : w.val a = WithZero.exp (f w.val) := by
  have hh := (mem_series hn).mp ha w
  unfold zeros placeOrder at hw
  unfold placeOrder at hh
  have he : f w.val = WithZero.log (w.val a) := by omega
  rw [he,WithZero.exp_log (val_ne_zero _ hn)]

omit [CharZero D] [IsAlgClosed k] in
theorem smaller_iff (hn : z ≠ 0) :
    w.val z < WithZero.exp (f w.val) ↔ 0 < zeros f z w := by
  rw [← not_le,← WithZero.log_le_log WithZero.exp_ne_zero (val_ne_zero _ hn),
    WithZero.log_exp,zeros,placeOrder]
  omega

theorem small_span (h : CurveField k D)
    (hd : Degree k f m) (hm : m ≤ 2) (hg : m = 1 ∨ 0 < gapGenus k D)
    (ha : a ∈ divisorSpace k f) (hb : b ∈ divisorSpace k f) (h₀ : a ≠ 0) (h₁ : b ≠ 0)
    (hw : zeros f a w = 0) (hu : 0 < zeros f b w) (hz : z ∈ divisorSpace k f) :
    ∃ c d : k, z = c • a + d • b := by
  have he := value_at_nonzero ha h₀ hw
  have hp := lt_of_le_of_ne zero_le' (val_ne_zero w.val h₀).symm
  have hl : w.val (z/a) ≤ 1 := by
    rw [map_div₀,div_le_iff₀ hp,one_mul,he]
    exact hz w
  obtain ⟨c,hc⟩ := h.residue w.property hl
  by_cases hn : z - c • a = 0
  · exact ⟨c,0,by rw [zero_smul,add_zero,sub_eq_zero.mp hn]⟩
  have hx : 0 < zeros f (z-c • a) w := by
    rw [← smaller_iff hn,← he,Algebra.smul_def,
      show z - algebraMap k D c * a = (z/a - algebraMap k D c)*a by
        rw [sub_mul,div_mul_cancel₀ _ h₀],map_mul]
    exact mul_lt_of_lt_one_left₀ hp hc
  have hs := (divisorSpace k f).sub_mem hz ((divisorSpace k f).smul_mem c ha)
  obtain ⟨d,hd'⟩ := proportional_at_zero h hd hm hg hs hb h₁ hx hu
  exact ⟨c,d,by rw [← hd',add_sub_cancel]⟩

end Septic.Price
