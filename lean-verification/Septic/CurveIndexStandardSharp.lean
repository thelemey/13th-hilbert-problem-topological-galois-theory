import Septic.CurveIndexStandardNinety
import Septic.CurveIndexNonzeroSixth

/-! Записка 04. §4. Усиление для стандартных координат до 120. -/
namespace Septic.CurveIndex
open Finset MulAction Price
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
    {x : Fin 7 → D} {H : Type} [Group H] [MulAction H (Point k D)]
variable {j d : ℕ} {i l : Fin 7}
variable [Finite H] [CharZero D] [IsAlgClosed k]

theorem standard_sharp [CharZero k] (h : CurveField k D) (hd : Degree k f m)
    (hs : SignedCoordinates (k:=k) H f x) (ho : SevenLengths H (Point k D) true 2520)
    (hz : ∀ i, x i ≠ 0) (hp : 0 < m) (ht : Transcendental k (x i / x l)) :
    120 ≤ m := by
  by_contra! hu
  have h₆ := Elementary.zeros h hd hs (sixth_nonzero h hd hs hz ho hp hu)
  have he := product_sixth ho (signed_product h hd hs hz) h₆ hp hu
  subst m
  have hh := system_bound h hd hs.1 hz ht (.inl rfl) (sixty_vanish h hd hs ho)
  exact hu.not_ge hh

end Septic.CurveIndex
