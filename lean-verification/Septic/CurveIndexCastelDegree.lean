import Septic.PriceCastel

/-! Записка 04. §5. Монотонность границы Кастельнуово по степени. -/
namespace Septic.CurveIndex
open Price
variable {m r g g₀ : ℕ} {es : List ℕ}

theorem compare_degree {d : ℕ} (hr : 2 ≤ r) (hd : d ≤ m) :
    castelFormula d r ≤ castelFormula m r := by
  rw [← castel_formula _ hr,← castel_formula _ hr]
  apply Nat.mul_le_mul_left
  exact (Finset.sum_le_sum (s:=Finset.range d)
    (fun i _ => Nat.sub_le_sub_right (Nat.sub_le_sub_right hd 1) ((i+1)*(r-1)))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hd) (fun _ _ _ => Nat.zero_le _))

end Septic.CurveIndex
