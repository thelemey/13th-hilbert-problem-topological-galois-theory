import Septic.NinetyRamification
import Septic.NinetyExistence

/-! Записка 52. Формула Римана–Гурвица даёт род 136 для построенного поля. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable [IsAlgClosed k] [CharZero k] [CharZero M] {u : Label → k} (m : Model l s z)
variable {S : Finset (Valuation M ℤᵐ⁰)} {d : Derivation k M M}

include m

theorem Model.branch_sum (B : Layers l s) (hd : d ≠ 0) :
    ∑ v ∈ B.two ∪ B.four ∪ B.seven, ramificationTerm d s v = 5310 := by
  have ha : Disjoint B.two B.four := disjoint_left.mpr fun _ hv hw =>
    m.parameter.branch_ne (B.two_mem.same B.four_mem hv hw)
  have hb : Disjoint (B.two ∪ B.four) B.seven := by
    refine disjoint_left.mpr fun v hv hw => ?_
    have ht : v s ≤ 1 := (mem_union.mp hv).elim B.two_mem.integral B.four_mem.integral
    exact ((B.seven_mem v).mp hw).2.not_ge (order_nonneg _ ht)
  rw [sum_union hb,sum_union ha,
    sum_congr rfl (fun _ hv => m.term_two B hd hv),
    sum_congr rfl (fun _ hv => m.term_four B hd hv),
    sum_congr rfl (fun _ hv => m.term_seven B hd hv)]
  norm_num [B.two_card,B.four_card,B.seven_card]

theorem Model.genus : gapGenus k M = 136 := by
  have h := m.properties.1
  obtain ⟨B⟩ := m.layers
  obtain ⟨d,hd⟩ := h.derivation
  obtain ⟨S,hS,hc,he⟩ := h.ramification_support hd m.trans
  let T := B.two ∪ B.four ∪ B.seven
  have ht : T ⊆ S := by
    intro v hv
    rcases mem_union.mp hv with hu | hu
    · rcases mem_union.mp hu with ha | ha
      · exact hc v ((B.two_mem v).mp ha).1 (by rw [m.term_two B hd ha]; decide)
      exact hc v ((B.four_mem v).mp ha).1 (by rw [m.term_four B hd ha]; decide)
    exact hc v ((B.seven_mem v).mp hu).1 (by rw [m.term_seven B hd hu]; decide)
  have hh : ∑ v ∈ T, ramificationTerm d s v = ∑ v ∈ S, ramificationTerm d s v :=
    sum_subset ht fun v hv => m.term_outside B hd (hS v hv)
  rw [he,h.canonical_eq hd,m.properties.2.2.1,show ∑ v ∈ T, ramificationTerm d s v = 5310 from
    m.branch_sum B hd] at hh
  omega

omit m [CharZero M] in
theorem genus_example (hl : Parameter l) :
    ∃ (L : IntermediateField k (Ambient k)) (t : L) (u : Label → L),
      (t : Ambient k) = coordinate k ∧ Model l t u ∧ FullCover k t u ∧ gapGenus k L = 136 ∧
        Nonempty (Layers l t) := by
  obtain ⟨L,t,u,he,hm⟩ := exists_model hl
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  exact ⟨L,t,u,he,hm,hm.properties,hm.genus,hm.layers⟩

end Septic.Ninety
