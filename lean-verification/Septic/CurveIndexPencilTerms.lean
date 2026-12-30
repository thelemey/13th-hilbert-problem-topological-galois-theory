import Septic.CurveIndexPencilLayers
import Septic.GenusCanonical

/-! Записка 04. §§4, 7. Все локальные слагаемые в формуле Римана–Гурвица. -/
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
variable {S : Finset (Valuation M ℤᵐ⁰)} {d : Derivation k M M}
variable [CharZero k] [CharZero M] [IsAlgClosed k] (m : PencilModel k j s z)
include m

variable (B : PencilLayers k j s) (hd : d ≠ 0)

include B hd

omit B in
theorem PencilModel.term_at (hs : Value w s a) :
    ramificationTerm d s w.val = (if a = 0 then 7 else if a = criticalParameter j k then 2 else 1) - 1 := by
  have hh := m.finite_order hs
  have hp : 0 < placeOrder w.val (algebraMap k M a - s) := by
    rw [hh];split_ifs <;> decide
  rw [m.fields.1.finite_term w.property hd (a:=a) (by unfold fiberMult; omega),
    fiberMult,Int.toNat_of_nonneg hp.le,hh]

theorem PencilModel.term_two (hv : v ∈ B.two) : ramificationTerm d s v = 1 := by
  have hh := m.term_at hd (finite_value B.two_mem hv)
  rw [if_neg (critical_data m.shape k).1,if_pos rfl] at hh
  exact hh

theorem PencilModel.term_seven (hv : v ∈ B.seven) : ramificationTerm d s v = 6 := by
  have hh := m.term_at hd (finite_value B.seven_mem hv)
  rw [if_pos rfl] at hh
  exact hh

theorem PencilModel.term_poles (hv : v ∈ B.poles) : ramificationTerm d s v = (↑(Nat.lcm (7-j) j):ℤ)-1 := by
  obtain ⟨hu,hn⟩ := (B.poles_mem v).mp hv
  rw [m.fields.1.pole_term hu hd hn,poleOrder,m.pole_order hu hn]
  simp

theorem PencilModel.term_outside (hv : CurvePlace k v) (hn : v ∉ B.two ∪ B.seven ∪ B.poles) :
    ramificationTerm d s v = 0 := by
  simp only [mem_union,not_or] at hn
  have ht : v s ≤ 1 := le_of_not_gt fun hh =>
    hn.2 ((B.poles_mem v).mpr ⟨hv,order_of_pole v hh⟩)
  obtain ⟨a,ha⟩ := value_exists (w:=⟨v,hv⟩) m.fields.1 ht
  have hh := m.term_at hd ha
  have hu : v (algebraMap k M a - s) < 1 := by
    rw [← neg_sub,v.map_neg]
    exact value_iff.mp ha
  have h₀ : a ≠ 0 := fun he => hn.1.2 ((B.seven_mem v).mpr ⟨hv,he ▸ hu⟩)
  have h₁ : a ≠ criticalParameter j k := fun he => hn.1.1 ((B.two_mem v).mpr ⟨hv,he ▸ hu⟩)
  rw [if_neg h₀,if_neg h₁,sub_self] at hh
  exact hh

end Septic.CurveIndex
