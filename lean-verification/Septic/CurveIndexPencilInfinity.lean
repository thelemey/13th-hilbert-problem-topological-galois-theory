import Septic.CurveIndexPencilPoleCycle

/-! Записка 04. §§4, 7. Порядок инерции в бесконечности как НОК длин двух циклов. -/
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
variable [IsAlgClosed k] [CharZero k] [CharZero M] [IsGalois k⟮s⟯ M]

theorem pencil_infinity (hj : j = 1 ∨ j = 2)
    (h : CurveField k M) (ht : Transcendental k s)
    (hz : sevenPolynomial z = pencil j s) (hi : Function.Injective z)
    (hg : adjoin k⟮s⟯ (Set.range z) = ⊤) (hs : 1 < w.val s) :
    Nat.card (inertia k⟮s⟯ w) = Nat.lcm (7-j) j := by
  obtain ⟨hl,hu⟩ := pencil_pole_count hj hz hs
  have hc := pole_cycle hj h ht hz hi hs
  apply label_index h ht hg hc
  · intro i
    split
    · exact Nat.dvd_lcm_left _ _
    exact Nat.dvd_lcm_right _ _
  apply Nat.lcm_dvd
  · obtain ⟨i,hi'⟩ := card_pos.mp (lt_of_lt_of_eq (by omega : 0 < 7-j) hl.symm)
    have hh := (hc i).divides
    rwa [if_pos (mem_filter.mp hi').2] at hh
  obtain ⟨i,hi'⟩ := card_pos.mp (lt_of_lt_of_eq (by omega : 0 < j) hu.symm)
  have hh := (hc i).divides
  rwa [if_neg (mem_filter.mp hi').2.not_gt] at hh

end Septic.CurveIndex
