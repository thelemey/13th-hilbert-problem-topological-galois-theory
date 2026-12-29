import Septic.TameOrder

/-! Записка 52. Длина цикла на корне по порядку нуля и верхней границе на число его образов. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
open MulAction
variable {D : IntermediateField k M} {π : M}

theorem short_period (g : M ≃ₐ[D] M) (x : M) (S : Finset M) {m : ℕ}
    (hc : S.card ≤ m) (hm : ∀ i : ℕ, (g^i) x ∈ S) :
    ∃ r : ℕ, 0 < r ∧ r ≤ m ∧ (g^r) x = x := by
  obtain ⟨i,hi,j,hj,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=fun i => (g^i) x) (show S.card < (range (m+1)).card by rw [card_range]; omega)
    (fun i _ => hm i)
  rw [mem_range] at hi hj
  have hh (a b : ℕ) (hl : a < b) (hu : b < m+1) (ha : (g^a) x = (g^b) x) :
      ∃ r : ℕ, 0 < r ∧ r ≤ m ∧ (g^r) x = x := by
    refine ⟨b-a,by omega,by omega,(g^a).injective ?_⟩
    change (g^a*g^(b-a)) x = _
    rw [← pow_add,Nat.add_sub_of_le hl.le,ha]
  rcases lt_or_gt_of_ne hn with hl|hl
  · exact hh _ _ hl hj he
  exact hh _ _ hl hi he.symm

theorem period [IsAlgClosed k] [CharZero k] [Finite (inertia D w)]
    (h : CurveField k M) (g : inertia D w) (hx : x ≠ 0) (hn : 0 < placeOrder w.val x)
    {m : ℕ} (he : (orderOf g : ℤ) = m * placeOrder w.val x)
    (S : Finset M) (hc : S.card ≤ m) (hm : ∀ i : ℕ, (g.val^i) x ∈ S) :
    (g.val^m) x = x := by
  obtain ⟨r,hr,hl,hr'⟩ := short_period g.val x S hc hm
  have hd := fixes_power h g hx (Int.toNat_of_nonneg hn.le).symm hr'
  have hu := Nat.le_of_dvd (Nat.mul_pos hr (by omega : 0 < (placeOrder w.val x).toNat)) hd
  have hh : (m:ℤ)*placeOrder w.val x ≤ (r:ℤ)*placeOrder w.val x := by
    rw [← he]
    have hh' : (orderOf g : ℤ) ≤ ((r * (placeOrder w.val x).toNat : ℕ) : ℤ) := by exact_mod_cast hu
    rwa [Nat.cast_mul,Int.toNat_of_nonneg hn.le] at hh'
  have := le_of_mul_le_mul_right hh hn
  rwa [show m = r by omega]

end Septic.Ninety
