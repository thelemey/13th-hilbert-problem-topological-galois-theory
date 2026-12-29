import Septic.TraceUnit

/-! Записка 49, §7. Порядки функций двойственного базиса в полюсе. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}
    {b : Fin n → ℕ} {u : Fin n → M} {z : M} {i : Fin n}

def TracePartner (K : IntermediateField F M) (u : Fin n → M) (i : Fin n) (z : M) : Prop :=
  ∀ j, localTrace K (z * u j) = if j = i then 1 else 0

theorem TracePartner.ne_zero {K : IntermediateField F M} (h : TracePartner K u i z) : z ≠ 0 := by
  intro hz
  have hh := h i
  simp [hz,localTrace] at hh

theorem TracePartner.order [CharZero M] [IsAlgClosed F] (h : CurveField F M)
    (hp : SinglePole F v n x) (hv : CurvePlace F v)
    (hu : ∀ j, SinglePole F v (j.val+n*b j) (u j)) (hz : TracePartner F⟮x⟯ u i z) :
    placeOrder v z = ((i.val+n*b i : ℕ) : ℤ) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hm := Int.emod_nonneg (placeOrder v z) (show (n:ℤ) ≠ 0 by omega)
  have hl := Int.emod_lt_of_pos (placeOrder v z) (show (0:ℤ) < n by omega)
  let j : Fin n := ⟨(placeOrder v z % n).toNat,by omega⟩
  have he : (j.val:ℤ) = placeOrder v z % n := Int.toNat_of_nonneg hm
  have ho : (n:ℤ) ∣ placeOrder v (z * u j) := by
    refine ⟨(placeOrder v z / n) - b j,?_⟩
    rw [order_mul _ hz.ne_zero (hu j).1,(hu j).2.1,Nat.cast_add,Nat.cast_mul,he]
    linear_combination -(Int.emod_add_mul_ediv (placeOrder v z) n)
  obtain ⟨hh,ht⟩ := hp.trace_same h hn hv (mul_ne_zero hz.ne_zero (hu j).1) ho
  have hji : j = i := by
    by_contra hji
    exact hh ((hz j).trans (if_neg hji))
  rw [hji,hz i,if_pos rfl,order_of_unit _ (map_one _),
    order_mul _ hz.ne_zero (hu i).1,(hu i).2.1] at ht
  omega

end Septic
