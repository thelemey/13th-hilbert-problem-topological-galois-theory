import Septic.CurveIndexMomentFilter
import Mathlib.Data.Nat.Cast.Field

/-! Записка 04. §7. После обнуления первых m моментов остаётся более m разных ненулевых значений. -/
namespace Septic.CurveIndex
open Finset Equiv
open scoped Classical
variable {k : Type} [Field k] {m n : ℕ} {x : Fin n → k}

theorem many_values [CharZero k] (hx : ∀ j : Fin m, ∑ i, x i ^ (j.val+1) = 0)
    (hn : ∃ i, x i ≠ 0) : m < (nonzeroValues x).card := by
  obtain ⟨i,hi⟩ := hn
  let T := (nonzeroValues x).erase (x i)
  have hm : x i ∈ nonzeroValues x := mem_nonzero_values.mpr ⟨hi,i,rfl⟩
  have hc : T.card + 1 = (nonzeroValues x).card := card_erase_add_one hm
  by_contra! hh
  have h := filtered_moment hx T 0 (by omega)
  simp only [zero_add,pow_one] at h
  let S := univ.filter (fun j => x j = x i)
  have he (j) (_ : j ∈ univ) (hj : j ∉ S) : x j * ∏ a ∈ T, (x j - a) = 0 := by
    by_cases hz : x j = 0
    · rw [hz,zero_mul]
    have ht : x j ∈ T := mem_erase.mpr
      ⟨fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩),mem_nonzero_values.mpr ⟨hz,j,rfl⟩⟩
    rw [prod_eq_zero ht (sub_self _),mul_zero]
  have hs : S.card ≠ 0 := (card_pos.mpr (show S.Nonempty from ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)).ne'
  have hu : ∏ a ∈ T, (x i - a) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ ha => sub_ne_zero.mpr (mem_erase.mp ha).1.symm
  rw [← sum_subset (subset_univ S) he,
    sum_congr rfl (fun j hj => congrArg (fun b => b * ∏ a ∈ T, (b-a)) (mem_filter.mp hj).2),
    sum_const,nsmul_eq_mul] at h
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hs) (mul_ne_zero hi hu) h

end Septic.CurveIndex
