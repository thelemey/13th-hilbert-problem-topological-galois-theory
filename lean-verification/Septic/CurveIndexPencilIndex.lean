import Septic.CurveIndexPencilEvenBranch
import Septic.CurveIndexPencilBundle
import Septic.CurveIndexBundleBounds

/-! Записка 04. §7. Точные индексы орбит на нормализациях обеих кривых. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}
open Pic
variable {w : Place k M} {a b : k} {u : Label → k}
variable [CharZero k] [CharZero M] [IsAlgClosed k]
open Price

def pencilIndex (j : ℕ) : ℕ := if j = 1 then 120 else 72

theorem pencil_index_arithmetic {b : ℕ} (hj : j = 1 ∨ j = 2)
    (hb : b ∣ evenBound j) (hd : 2520 / b ∣ pencilDegree j) :
    2520 / b = pencilIndex j := by
  have he : evenBound j ∣ 2520 := by rcases hj with rfl|rfl <;> decide
  have hh : b ∣ 2520 := hb.trans he
  have hu : 2520 / b ∣ 2520 := ⟨b,(Nat.div_mul_cancel hh).symm⟩
  apply Nat.dvd_antisymm
  · have hc : pencilIndex j = Nat.gcd 2520 (pencilDegree j) := by
      rcases hj with rfl|rfl <;> decide
    rw [hc]
    exact Nat.dvd_gcd hu hd
  rw [Nat.dvd_div_iff_mul_dvd hh,mul_comm b]
  have hx : pencilIndex j * evenBound j ∣ 2520 := by rcases hj with rfl|rfl <;> decide
  exact (Nat.mul_dvd_mul_left (pencilIndex j) hb).trans hx

variable (m : PencilModel k j s z)
include m

theorem PencilModel.even_index {τ : A7 →* (M ≃ₐ[k] M)} (hi : Function.Injective τ)
    (hs : ∀ g, τ g s = s) (hz : ∀ g i, τ g (z i) = z (g.val i)) :
    constantIndex (fixedField τ.range) = pencilIndex j ∧
    Nat.setGcd {n | Bundle τ n} = pencilIndex j := by
  letI : Finite τ.range := Finite.of_surjective τ.rangeRestrict τ.rangeRestrict_surjective
  let F := fixedField τ.range
  letI : FiniteDimensional F M :=
    inferInstanceAs (FiniteDimensional (FixedPoints.subfield τ.range M) M)
  have ht : s ∈ F := by
    apply (mem_fixedField_iff _ _).mpr
    rintro _ ⟨g,rfl⟩
    exact hs g
  have hb := m.even_branch ht (even_fixed hs hz)
  obtain ⟨he,hr,_⟩ := bundle_formula m.fields.1 (MulEquiv.refl A7) hi
  have hd : Nat.setGcd {n | Bundle τ n} ∣ pencilDegree j :=
    Nat.setGcd_dvd_of_mem (s:={n | Bundle τ n}) (m.bundle hs)
  rw [he,hr] at hd
  have hh := hr.trans (pencil_index_arithmetic m.shape hb hd)
  exact ⟨hh,he.trans hh⟩

end Septic.CurveIndex
