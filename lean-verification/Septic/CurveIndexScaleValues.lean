import Septic.CurveIndexSectionArray

/-! Записка 04. §6. Нормировка в месте кривой и ненулевая специализация массива. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {τ : A7 →* (D ≃ₐ[k] D)} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
    {c : Array3 D}
open Threshold.Fano
variable {d : Array3 k}

theorem scale_exists (f : Valuation D ℤᵐ⁰ → ℤ) (w : Point k D) :
    ∃ a : D, a ≠ 0 ∧ placeOrder w.val a = f w.val := by
  obtain ⟨y,hy,he⟩ := uniformizer_order w.property.1
  exact ⟨y^(f w.val),zpow_ne_zero _ hy,by rw [order_zpow,he,mul_one]⟩

theorem scale_regular (ha : a ≠ 0) (ho : placeOrder w.val a = f w.val)
    (hs : z ∈ divisorSpace k f) : w.val (a*z) ≤ 1 := by
  by_cases hz : z = 0
  · rw [hz,mul_zero,map_zero];exact zero_le'
  rw [← not_lt,← order_neg _ (mul_ne_zero ha hz),order_mul _ ha hz,ho,add_comm]
  exact not_lt.mpr ((mem_series hz).mp hs _)

theorem scale_nonzero (ha : a ≠ 0) (ho : placeOrder w.val a = f w.val)
    (hz : z ≠ 0) (hs : z ∈ divisorSpace k f) (hn : zeros f z w = 0)
    {u : k} (hu : Value w (a*z) u) : u ≠ 0 := by
  rintro rfl
  rw [value_iff,map_zero,sub_zero,← order_pos _ (mul_ne_zero ha hz),
    order_mul _ ha hz,ho,add_comm,← zeros_order hz hs,hn,Nat.cast_zero] at hu
  exact lt_irrefl _ hu

def Values (w : Point k D) (a : D) (c : Array3 D) (d : Array3 k) : Prop :=
  ∀ i j l, Value w (a * c i j l) (d i j l)

theorem scale_array [IsAlgClosed k] [CharZero k] [CharZero D]
    (h : CurveField k D) (hi : Function.Injective τ) (hd : Degree k f 84)
    (hf : Preserved τ f) (hc : SectionArray τ f c)
    (ha : a ≠ 0) (ho : placeOrder w.val a = f w.val) :
    ∃ d : Array3 k, Values w a c d ∧ ∃ i j l, d i j l ≠ 0 := by
  choose d hv using fun i j l => value_exists h (w:=w) (scale_regular ha ho (hc.section_mem i j l))
  obtain ⟨g,hg⟩ := hf.move h hd hi seven_orders
    (by rw [order_A7];decide) (hc.section_mem _ _ _) hc.nonzero w
  have hn := (map_ne_zero_iff (τ g) (τ g).injective).mpr hc.nonzero
  rw [hc.equivariant] at hg hn
  exact ⟨d,hv,_,_,_,scale_nonzero ha ho hn (hc.section_mem _ _ _) hg (hv _ _ _)⟩

end Septic.CurveIndex
