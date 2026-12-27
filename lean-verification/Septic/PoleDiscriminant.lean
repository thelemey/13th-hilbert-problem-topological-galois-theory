import Septic.DeterminantOrder

/-! Записка 45. Верхняя оценка полюса дискриминанта через число
лакун в одной точке. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {n g : ℕ}
    {u : Fin n → M} {b : Fin n → ℕ}

theorem SinglePole.det_ne [IsAlgClosed F] [CharZero M]
    (hx : SinglePole F v n x) (hv : CurvePlace F v) (hn : 0 < n) (h : CurveField F M)
    (hu : ∀ i, SinglePole F v (i.val+n*b i) (u i)) :
    (traceArray F⟮x⟯ u).det ≠ 0 := by
  rw [trace_array_det]
  exact (map_ne_zero_iff _ (algebraMap F⟮x⟯ M).injective).mpr (hx.discriminant hv hn h hu)

theorem SinglePole.det_bound [IsAlgClosed F] [CharZero M]
    (hx : SinglePole F v n x) (hv : CurvePlace F v) (hn : 0 < n) (h : CurveField F M)
    (hu : ∀ i, SinglePole F v (i.val+n*b i) (u i)) (hb : ∑ i, b i ≤ g) :
    -placeOrder v (traceArray F⟮x⟯ u).det ≤ (n:ℤ)*(n-1)+2*n*g := by
  let r (i : Fin n) : ℤ := (↑(i.val+n*b i) : ℤ)
  have he (i j : Fin n) :
      v (traceArray F⟮x⟯ u i j) ≤ WithZero.exp (r i + r j) := by
    refine (hx.trace_bound hn hv h (u i*u j)).trans ?_
    rw [map_mul,WithZero.exp_add,val_from_order (hu i).1 (hu i).2.1,
      val_from_order (hu j).1 (hu j).2.1]
  have hh := order_from_val (hx.det_ne hv hn h hu) (val_determinant _ r r he)
  have hl := sum_pole_orders b hb
  have hu' : 2 * ∑ i, r i ≤ (n:ℤ)*(n-1)+2*n*g := by
    unfold r
    rw [← Nat.cast_sum]
    have hh' := Int.ofNat_le.mpr hl
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hh'
    push_cast
    exact hh'
  omega

end Septic
