import Septic.CurveIndexSimpleProduct
import Septic.NormCombination

/-! Записка 04. §4. В простом нуле произведения ровно одна координата имеет положительный порядок. -/
namespace Septic.CurveIndex
open Finset MulAction Price
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
    {x : Fin 7 → D} {H : Type} [Group H] [MulAction H (Point k D)]

theorem zeros_product (hx : ∀ i, x i ∈ divisorSpace k f) (hn : ∀ i, x i ≠ 0)
    (w : Point k D) :
    zeros (timesDiv 7 f) (∏ i, x i) w = ∑ i, zeros f (x i) w := by
  have he (i) : (zeros f (x i) w : ℤ) = placeOrder w.val (x i) + f w.val :=
    Int.toNat_of_nonneg ((mem_series (hn i)).mp (hx i) w)
  have hh : ((∑ i, zeros f (x i) w : ℕ) : ℤ) =
      placeOrder w.val (∏ i, x i) + timesDiv 7 f w.val := by
    rw [Nat.cast_sum,sum_congr rfl (fun i _ => he i),sum_add_distrib,
      order_product _ _ (fun i _ => hn i),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rfl
  rw [zeros,← hh,Int.toNat_natCast]

theorem coordinate_ratio (hx : ∀ i, x i ∈ divisorSpace k f) (hn : ∀ i, x i ≠ 0)
    (w : Point k D) (hw : 0 < zeros f (x 0) w)
    (hp : zeros (timesDiv 7 f) (∏ i, x i) w ≤ 1) (i : Fin 7) (hi : i ≠ 0) :
    w.val (x 0 / x i) < 1 := by
  rw [zeros_product hx hn,← add_sum_erase _ _ (mem_univ 0)] at hp
  have he : zeros f (x i) w ≤ ∑ j ∈ univ.erase 0, zeros f (x j) w :=
    single_le_sum (f:=fun j => zeros f (x j) w) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hi,mem_univ _⟩)
  have hz : zeros f (x i) w = 0 := by omega
  rw [← order_pos _ (div_ne_zero (hn 0) (hn i)),order_div _ (hn 0) (hn i)]
  unfold zeros at hw hz
  omega

end Septic.CurveIndex
