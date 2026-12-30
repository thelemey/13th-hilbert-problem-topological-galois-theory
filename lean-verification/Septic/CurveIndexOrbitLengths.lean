import Septic.CurveIndexOrbitBundle
import Septic.CurveIndexTenSections

/-! Записка 04. §3. Семь длин орбит и делимость на шесть. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {H : Subgroup G} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
variable [FiniteDimensional F D]

def lengths : Finset ℕ := {360,420,504,630,840,1260,2520}

theorem lengths_gcd : lengths.gcd id = 6 := by decide

theorem lengths_six {n : ℕ} (hn : n ∈ lengths) : 6 ∣ n := by
  rw [← lengths_gcd]
  exact Finset.gcd_dvd (f:=id) hn

theorem length_of_product {n r : ℕ} (hp : 0 < r) (hh : r ≤ 7) (hu : n*r = 2520) :
    n ∈ lengths := by
  have hs : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  simp only [lengths,mem_insert,mem_singleton]
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem orbit_length [IsAlgClosed k] [CharZero k] (h : CurveField k D)
    (e : Deck F ≃* A7) (w : Point k D) :
    Nat.card (orbit (Deck F) w) ∈ lengths := by
  obtain ⟨g,hg⟩ := Ninety.generator (D:=F) (w:=w) h
  have hh := seven_orders (e g.val)
  rw [MulEquiv.orderOf_eq,Subgroup.orderOf_coe,hg] at hh
  have hu := orbit_card F w
  rw [Nat.card_congr e.toEquiv,order_A7] at hu
  have hp : 0 < Nat.card (inertia F w) := Nat.card_pos
  exact length_of_product hp hh hu

theorem six_index [IsAlgClosed k] [CharZero k] (h : CurveField k D) (e : Deck F ≃* A7) :
    6 ∣ constantIndex F := by
  apply Nat.dvd_setGcd_iff.mpr
  rintro _ ⟨w,rfl⟩
  exact lengths_six (orbit_length h e w)

end Septic.CurveIndex
