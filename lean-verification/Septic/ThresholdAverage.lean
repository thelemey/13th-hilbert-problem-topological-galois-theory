import Septic.ThresholdMarks
import Septic.ThresholdSubgroup

/-! Записка 53. Суммирование формулы по всем точечным стабилизаторам. Оценка для нетранзитивного действия подгруппы. -/
namespace Septic.Threshold
open Finset IntermediateField Module Pic MulAction
open scoped Classical IntermediateField WithZero Septic.Ninety
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : IntermediateField k M}
    {v : Valuation D ℤᵐ⁰} {w : Place k M}
variable {G : Type} [Group G] [Fintype G] (Y : Type) [Fintype Y] [MulAction G Y]

omit [Fintype G] in
theorem stab_total [IsPretransitive G Y] [Nonempty Y] :
    (∑ y : Y, (Nat.card (stabilizer G y) : ℤ)) = Nat.card G := by
  have hp : 0 < (Fintype.card Y : ℤ) := by exact_mod_cast Fintype.card_pos
  apply mul_left_cancel₀ hp.ne'
  rw [mul_sum]
  conv_rhs => rw [← nsmul_eq_mul,← Finset.card_univ,← sum_const]
  refine sum_congr rfl fun y _ => ?_
  have he := Nat.card_congr (orbitProdStabilizerEquivGroup G y)
  rw [Nat.card_prod,orbit_eq_univ,Nat.card_univ,Nat.card_eq_fintype_card (α:=Y)] at he
  exact_mod_cast he

omit [Fintype G] in
theorem stab_sub [Finite G] [IsPretransitive G Y] [Nonempty Y] (H : Subgroup G) :
    (∑ y : Y, (Nat.card (stabilizer H y) : ℤ)) ≤ Nat.card G := by
  rw [← stab_total (G:=G) Y]
  refine sum_le_sum (fun y _ => Int.ofNat_le.mpr ?_)
  let f : stabilizer H y → stabilizer G y := fun g => ⟨g.val.val,g.property⟩
  exact Nat.card_le_card_of_injective f (fun _ _ he => Subtype.ext (Subtype.ext
    (congrArg (fun z : stabilizer G y => z.val) he)))

theorem average [CharZero k] [CharZero M] [IsAlgClosed k] [FiniteDimensional D M]
    (π : G ≃* Aut D) (h : CurveField k M) (U : Finset (Place k M)) :
    (∑ w ∈ U, cost Y (localGroup π w)) ≤
      (Nat.card Y : ℤ) * (2 * (gapGenus k M:ℤ) - 2) +
      2 * ∑ y : Y, (Nat.card (stabilizer G y) : ℤ) := by
  simp_rw [cost_eq]
  rw [sum_comm]
  refine le_trans (sum_le_sum (fun y _ => sub_bound π (stabilizer G y) h U)) ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
    Nat.card_eq_fintype_card (α:=Y)]

end Septic.Threshold
