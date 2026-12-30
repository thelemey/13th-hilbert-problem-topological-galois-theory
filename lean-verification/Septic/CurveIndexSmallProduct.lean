import Septic.CurveIndexRemoveOrbit

/-! Записка 04. §4. Полный список допустимых сумм длин орбит ниже 840 и степеней меньше 120. -/
namespace Septic.CurveIndex
open Finset MulAction Price
open scoped Classical
variable {X H : Type} [Group H] [Finite H] [MulAction H X] {m : ℕ}

omit [Finite H] in
theorem seven_orbit (ho : SevenLengths H X true 2520) (x : X) :
    Nat.card (orbit H x) = 360 ∨ Nat.card (orbit H x) = 420 ∨
    Nat.card (orbit H x) = 504 ∨ Nat.card (orbit H x) = 630 ∨
    840 ≤ Nat.card (orbit H x) := by
  obtain ⟨e,he,hc⟩ := ho x
  have ht := List.mem_toFinset.mpr he
  rw [order_lists.2.2.2.1] at ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem small_spectrum (ho : SevenLengths H X true 2520) (h : Realized H X m)
    (hp : 0 < m) (hu : m < 840) :
    m = 360 ∨ m = 420 ∨ m = 504 ∨ m = 630 ∨ m = 720 ∨ m = 780 := by
  obtain ⟨x,r,he,hr⟩ := remove_orbit h hp
  have hh := seven_orbit ho x
  by_cases hn : r = 0
  · omega
  obtain ⟨y,hy⟩ := hr.small (by omega) (a7_length ho) (by omega)
  have := seven_orbit ho y
  omega

theorem product_candidates (ho : SevenLengths H X true 2520)
    (h : Realized H X (7*m)) (hp : 0 < m) (hu : m < 120) :
    m = 60 ∨ m = 72 ∨ m = 90 := by
  have hh := small_spectrum ho h (by omega) (by omega)
  omega

theorem product_sixth (ho : SevenLengths H X true 2520)
    (h : Realized H X (7*m)) (he : Realized H X (6*m)) (hp : 0 < m) (hu : m < 120) :
    m = 60 := by
  have hh := product_candidates ho h hp hu
  have hl := small_spectrum ho he (by omega) (by omega)
  omega

end Septic.CurveIndex
