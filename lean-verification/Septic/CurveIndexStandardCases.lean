import Septic.CurveIndexSmallProduct
import Septic.CurveIndexOrderedSection

/-! Записка 04. §4. Исходная развилка на 60 и 72 и обе системы пяти уравнений. -/
namespace Septic.CurveIndex
open Finset MulAction Price
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
    {x : Fin 7 → D} {H : Type} [Group H] [MulAction H (Point k D)]
variable {j d : ℕ} {i l : Fin 7}
variable [Finite H] [CharZero D] [IsAlgClosed k]

theorem low_vanish (h : CurveField k D) (hd : Degree k f m)
    (hs : SignedCoordinates (k:=k) H f x) (ho : SevenLengths H (Point k D) true 2520)
    (hp : 0 < m) (hn : 0 < n) (hu : n*m < 360) : Elementary.e x n = 0 := by
  by_contra he
  exact hu.not_ge ((Elementary.zeros h hd hs he).lower (Nat.mul_pos hn hp) (a7_length ho))

theorem sixty_vanish (h : CurveField k D) (hd : Degree k f 60)
    (hs : SignedCoordinates (k:=k) H f x) (ho : SevenLengths H (Point k D) true 2520) :
    ∀ d, chosen 1 d → Elementary.e x d = 0 := by
  intro d hd'
  unfold chosen at hd'
  exact low_vanish h hd hs ho (by decide) hd'.1 (by omega)

theorem seventy_two_vanish (h : CurveField k D) (hd : Degree k f 72)
    (hs : SignedCoordinates (k:=k) H f x) (ho : SevenLengths H (Point k D) true 2520) :
    ∀ d, chosen 2 d → Elementary.e x d = 0 := by
  intro d hd'
  unfold chosen at hd'
  by_cases he : d = 6
  · subst d
    by_contra hn
    have := small_spectrum ho (Elementary.zeros h hd hs hn) (by decide) (by decide)
    omega
  exact low_vanish h hd hs ho (by decide) hd'.1 (by omega)

theorem standard_cases (h : CurveField k D) (hd : Degree k f m)
    (hs : SignedCoordinates (k:=k) H f x) (ho : SevenLengths H (Point k D) true 2520)
    (hz : ∀ i, x i ≠ 0) (hp : 0 < m) (hu : m < 90) :
    (m = 60 ∧ ∀ d, chosen 1 d → Elementary.e x d = 0) ∨
    (m = 72 ∧ ∀ d, chosen 2 d → Elementary.e x d = 0) := by
  rcases product_candidates ho (signed_product h hd hs hz) hp (by omega) with rfl|rfl|rfl
  · exact .inl ⟨rfl,sixty_vanish h hd hs ho⟩
  · exact .inr ⟨rfl,seventy_two_vanish h hd hs ho⟩
  omega

end Septic.CurveIndex
