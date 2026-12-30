import Septic.CurveIndexMarkTrans
import Septic.CurveIndexPencilCritical

/-! Записка 04. §4. Критическая метка и невозможность кратного корня при переменном модуле. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M]
variable {z : Fin 7 → M}
variable {a b : M} {i l : Fin 7}

theorem TrinomialRoot.critical_mark [CharZero M] (h : TrinomialRoot j a b x)
    (hj : j = 1 ∨ j = 2) (hb : b ≠ 0)
    (hd : (sparse j a b).derivative.eval x = 0) : mark j a b x = criticalMark j M := by
  rcases hj with rfl|rfl <;>
    norm_num [TrinomialRoot,sparse,derivative_mul,derivative_pow,mark,criticalMark] at h hd ⊢
  · field_simp
    linear_combination 7*h - x*hd
  · field_simp
    linear_combination 7*h - x*hd

theorem TrinomialRoot.regular [CharZero M] (h : TrinomialRoot j a b x)
    (hj : j = 1 ∨ j = 2) (hb : b ≠ 0) (ht : Transcendental k (modulus j a b)) :
    (sparse j a b).derivative.eval x ≠ 0 := by
  intro hd
  have he := (h.marked hb).solve (by omega)
  rw [h.critical_mark hj hb hd,← (critical_data hj M).2.1.solve (by omega)] at he
  have hh : modulus j a b = algebraMap k M (criticalParameter j k) := by
    rcases hj with rfl|rfl <;> simpa [criticalParameter,map_ofNat] using he
  exact ht (hh.symm ▸ isAlgebraic_algebraMap (A:=M) (criticalParameter j k))

theorem same_mark (hj : j = 1 ∨ j = 2) (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : TrinomialRoot j a b x) (hy : TrinomialRoot j a b y)
    (he : mark j a b x = mark j a b y) : x = y := by
  have hh := ratio_from_marks hj ha hb hx hy
  rw [he,ratio_from_marks hj ha hb hy hy,div_self (hy.ne (by omega) hb)] at hh
  exact (div_eq_one_iff_eq (hy.ne (by omega) hb)).mp hh.symm

end Septic.CurveIndex
