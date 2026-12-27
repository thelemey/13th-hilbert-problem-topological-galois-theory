import Septic.RationalOrder
import Mathlib.RingTheory.Discriminant

/-! Записка 45. Минимальные полюса в разных классах дают базис
поля над F(x). Дискриминант этого базиса отличен от нуля. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {n g : ℕ}
    {u : Fin n → M} {b : Fin n → ℕ}
open Module

theorem order_residue_eq (i j : Fin n) (hi : (n:ℤ) ∣ (i.val:ℤ)-j.val) : i = j := by
  have he : (j.val:ℤ) ≡ i.val [ZMOD n] := Int.modEq_iff_dvd.mpr hi
  unfold Int.ModEq at he
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at he
  exact Fin.ext (by omega)

theorem SinglePole.independent (hx : SinglePole F v n x) (hv : CurvePlace F v)
    (hu : ∀ i, SinglePole F v (i.val+n*b i) (u i)) : LinearIndependent F⟮x⟯ u := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  by_contra hi
  let f (j : Fin n) := c j • u j
  have he (j : Fin n) (hj : f j ≠ 0) : (n:ℤ) ∣ placeOrder v (f j) + j.val := by
    have hh := hv.rational_order (x := x) (by rw [hx.2.1];omega) (c j).property
    rw [hx.2.1,neg_dvd] at hh
    change (n:ℤ) ∣ placeOrder v ((c j).val*u j) + j.val
    have h₀ : (c j).val ≠ 0 := left_ne_zero_of_mul (show (c j).val*u j ≠ 0 from hj)
    rw [order_mul v h₀ (hu j).1,(hu j).2.1,Nat.cast_add,Nat.cast_mul,
      show placeOrder v (c j).val + -((j.val:ℤ)+n*b j) + j.val =
        placeOrder v (c j).val - (n:ℤ)*b j by ring]
    exact dvd_sub hh (dvd_mul_right _ _)
  have ht (i) (_ : i ∈ univ) (j) (_ : j ∈ univ) (ha : f i ≠ 0) (hb : f j ≠ 0)
      (hh : placeOrder v (f i) = placeOrder v (f j)) : i = j := by
    have hl := dvd_sub (he i ha) (he j hb)
    rw [hh,add_sub_add_left_eq_sub] at hl
    exact order_residue_eq _ _ hl
  obtain ⟨j,_,hj,hj'⟩ := single_order ht ⟨i,mem_univ _,smul_ne_zero hi (hu i).1⟩
  exact val_ne_zero v hj (hj'.symm.trans ((congrArg v hc).trans (map_zero v)))

theorem SinglePole.discriminant [IsAlgClosed F] [CharZero M]
    (hx : SinglePole F v n x) (hv : CurvePlace F v) (hn : 0 < n) (h : CurveField F M)
    (hu : ∀ i, SinglePole F v (i.val+n*b i) (u i)) :
    Algebra.discr F⟮x⟯ u ≠ 0 := by
  letI := finite_parameter h.fg h.trdeg (hx.transcendental hv hn)
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hc : Fintype.card (Fin n) = finrank F⟮x⟯ M := by rw [Fintype.card_fin,hx.degree hv hn h]
  simpa only [coe_basisOfLinearIndependentOfCardEqFinrank] using
    Algebra.discr_not_zero_of_basis F⟮x⟯
      (basisOfLinearIndependentOfCardEqFinrank (hx.independent hv hu) hc)

end Septic
