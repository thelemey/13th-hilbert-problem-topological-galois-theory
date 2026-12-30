import Septic.CurveIndexTrinomialRatio
import Septic.CurveIndexOrbitEquation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.AlgebraicClosure

/-! Записка 04. §4. Трансцендентность модуля непостоянного упорядоченного семейства. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M]

variable {z : Fin 7 → M}
variable {a b : M} {i l : Fin 7}

theorem ordered_root (he : orderedPoly z = sparse j a b) (i : Fin 7) :
    TrinomialRoot j a b (z i) := by
  have hh : (orderedPoly z).eval (z i) = 0 := by
    rw [orderedPoly,eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  rw [he] at hh
  simpa [sparse,TrinomialRoot] using hh

theorem middle_ne (he : orderedPoly z = sparse j a b) (hl : z l ≠ 0)
    (ht : Transcendental k (z i / z l)) : a ≠ 0 := by
  rintro rfl
  have hx (r) : (z r)^7 + b = 0 := by simpa [TrinomialRoot] using ordered_root he r
  have hy : (z i)^7 = (z l)^7 := add_right_cancel ((hx i).trans (hx l).symm)
  apply ht
  apply IsAlgebraic.of_pow (n:=7) (by decide)
  rw [div_pow,hy,div_self (pow_ne_zero _ hl)]
  exact isAlgebraic_one

theorem OnPencil.algebraic [IsAlgClosed k] (h : OnPencil j s x)
    (hj : j < 7) (ha : IsAlgebraic k s) : IsAlgebraic k x := by
  have hm := mem_algebraicClosure_iff.mpr ha
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k M)] at hm
  obtain ⟨c,rfl⟩ := mem_bot.mp hm
  refine ⟨pencil j c,(pencil_monic hj _).ne_zero,?_⟩
  rw [← eval_map_algebraMap,pencil_map]
  exact pencil_root.mpr h

theorem modulus_trans [IsAlgClosed k] (hj : j = 1 ∨ j = 2)
    (he : orderedPoly z = sparse j a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : Transcendental k (z i / z l)) : Transcendental k (modulus j a b) := by
  intro hc
  have hm (r) := ((ordered_root he r).marked hb).algebraic (by omega) hc
  apply ht
  apply IsAlgebraic.of_pow (n:=j) (by omega)
  rw [← mark_ratio j ha hb]
  exact mem_algebraicClosure_iff.mp ((algebraicClosure k M).div_mem
    (mem_algebraicClosure_iff.mpr (hm i)) (mem_algebraicClosure_iff.mpr (hm l)))

end Septic.CurveIndex
