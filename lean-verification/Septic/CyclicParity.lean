import Septic.CyclicCaps

/-! Записка 34, §4. Точный множитель в формуле для
централизатора чётной перестановки. -/
namespace Septic.CyclicTarget
open Equiv Equiv.Perm Subgroup
open scoped Classical

variable {G : Type} [Group G]

theorem centralizer_index_two (H : Subgroup G) [H.Normal] (hi : H.index = 2)
    (x : H) :
    (if centralizer ({x.val} : Set G) ≤ H then 1 else 2) *
      Nat.card (centralizer ({x} : Set H)) =
      Nat.card (centralizer ({x.val} : Set G)) := by
  let C := centralizer ({x.val} : Set G)
  let e : centralizer ({x} : Set H) ≃ H.subgroupOf C :=
    { toFun := fun g => ⟨⟨g.val.val,mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val (mem_centralizer_singleton_iff.mp g.property))⟩,g.val.property⟩
      invFun := fun g => ⟨⟨g.val.val,g.property⟩,mem_centralizer_singleton_iff.mpr
        (Subtype.ext (mem_centralizer_singleton_iff.mp g.val.property))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hd := H.relIndex_dvd_index_of_normal C
  rw [hi] at hd
  have he : (if C ≤ H then 1 else 2) = H.relIndex C := by
    split
    next h => exact (relIndex_eq_one.mpr h).symm
    next h => exact ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left
      (mt relIndex_eq_one.mp h)).symm
  rw [Nat.card_congr e,he]
  exact (H.subgroupOf C).index_mul_card

theorem alternating_exact {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (x : alternatingGroup α) :
    (if (∀ d ∈ x.val.cycleType, Odd d) ∧ Fintype.card α ≤ x.val.cycleType.sum + 1 ∧
        ∀ d, x.val.cycleType.count d ≤ 1 then 1 else 2) *
      Nat.card (centralizer ({x} : Set (alternatingGroup α))) =
      centralSize (Fintype.card α) x.val.cycleType := by
  have h := centralizer_index_two _ alternatingGroup.index_eq_two x
  rw [centralizer_le_alternating_iff,nat_card_centralizer] at h
  split
  next hp => rw [if_pos hp] at h; exact h
  next hp => rw [if_neg hp] at h; exact h

end Septic.CyclicTarget
