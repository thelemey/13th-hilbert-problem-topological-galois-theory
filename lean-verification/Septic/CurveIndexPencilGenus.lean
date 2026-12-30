import Septic.CurveIndexPencilTerms

/-! Записка 04. §§4, 7. Роды полей упорядоченных меток по формуле Римана–Гурвица. -/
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

theorem PencilModel.branch_sum (B : PencilLayers k j s) (hd : d ≠ 0) :
    ∑ v ∈ B.two ∪ B.seven ∪ B.poles, ramificationTerm d s v = (if j = 1 then 11040 else 11376) := by
  have ha : Disjoint B.two B.seven := disjoint_left.mpr fun _ hv hw =>
    (critical_data m.shape k).1 (B.two_mem.same B.seven_mem hv hw)
  have hb : Disjoint (B.two ∪ B.seven) B.poles := by
    refine disjoint_left.mpr fun v hv hw => ?_
    have ht : v s ≤ 1 := (mem_union.mp hv).elim B.two_mem.integral B.seven_mem.integral
    exact ((B.poles_mem v).mp hw).2.not_ge (order_nonneg _ ht)
  rw [sum_union hb,sum_union ha,
    sum_congr rfl (fun _ hv => m.term_two B hd hv),
    sum_congr rfl (fun _ hv => m.term_seven B hd hv),
    sum_congr rfl (fun _ hv => m.term_poles B hd hv)]
  simp only [sum_const,nsmul_eq_mul,B.two_card,B.seven_card,B.poles_card]
  rcases m.shape with rfl|rfl <;> decide

theorem PencilModel.genus : gapGenus k M = if j = 1 then 481 else 649 := by
  have h := m.fields.1
  obtain ⟨B⟩ := m.layers
  obtain ⟨d,hd⟩ := h.derivation
  obtain ⟨S,hS,hc,he⟩ := h.ramification_support hd m.trans
  let T := B.two ∪ B.seven ∪ B.poles
  have ht : T ⊆ S := by
    intro v hv
    rcases mem_union.mp hv with hu | hu
    · rcases mem_union.mp hu with ha | ha
      · exact hc v ((B.two_mem v).mp ha).1 (by rw [m.term_two B hd ha]; decide)
      exact hc v ((B.seven_mem v).mp ha).1 (by rw [m.term_seven B hd ha]; decide)
    exact hc v ((B.poles_mem v).mp hu).1 (by rw [m.term_poles B hd hu]; rcases m.shape with rfl|rfl <;> decide)
  have hh : ∑ v ∈ T, ramificationTerm d s v = ∑ v ∈ S, ramificationTerm d s v :=
    sum_subset ht fun v hv => m.term_outside B hd (hS v hv)
  rw [he,h.canonical_eq hd,m.degree,show ∑ v ∈ T, ramificationTerm d s v = (if j = 1 then 11040 else 11376) from
    m.branch_sum B hd] at hh
  split_ifs at * <;> omega

end Septic.CurveIndex
