import Septic.CurveIndexStandardCases
import Septic.CurveIndexMarkBound

/-! Записка 04. §4. Граница 90 исходным методом через обе системы коэффициентов. -/
namespace Septic.CurveIndex
open Finset MulAction Price
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
    {x : Fin 7 → D} {H : Type} [Group H] [MulAction H (Point k D)]
variable {j d : ℕ} {i l : Fin 7}
variable [Finite H] [CharZero D] [IsAlgClosed k]

variable [CharZero k]

theorem system_bound (h : CurveField k D) (hd : Degree k f m)
    (hx : ∀ i, x i ∈ divisorSpace k f) (hz : ∀ i, x i ≠ 0)
    (ht : Transcendental k (x i / x l))
    (hj : j = 1 ∨ j = 2) (he : ∀ d, chosen j d → Elementary.e x d = 0) :
    (if j = 1 then 120 else 144) ≤ m :=
  trinomial_lower h hj hd (ordered_sparse hj he)
    (ordered_section hx (by omega)) (ordered_section hx (n:=0) (by decide))
    (constant_term_ne hz) (hz l) ht

theorem standard_ninety (h : CurveField k D) (hd : Degree k f m)
    (hs : SignedCoordinates (k:=k) H f x) (ho : SevenLengths H (Point k D) true 2520)
    (hz : ∀ i, x i ≠ 0) (hp : 0 < m) (ht : Transcendental k (x i / x l)) :
    90 ≤ m := by
  by_contra! hu
  rcases standard_cases h hd hs ho hz hp hu with ⟨_,he⟩|⟨_,he⟩
  · have := system_bound h hd hs.1 hz ht (.inl rfl) he
    change 120 ≤ m at this
    omega
  have := system_bound h hd hs.1 hz ht (.inr rfl) he
  change 144 ≤ m at this
  omega

end Septic.CurveIndex
