import Septic.BlockMoments

/-! Центрированные условия на семёрку и их ограничение на конфигурацию
с одной повторяющейся точкой. Множество меток s задаёт неподвижный блок. -/
namespace Septic
open Finset
variable {M : Type} [Field M] {x : Label → M} {s : Finset Label} {v : M}

def Centered (x : Label → M) : Prop :=
  7*(∑ i, x i^2) = (∑ i, x i)^2 ∧ 49*(∑ i, x i^3) = (∑ i, x i)^3

def repeated (s : Finset Label) (x : Label → M) (v : M) (i : Label) : M :=
  if i ∈ s then x i else v

theorem repeated_sum (s : Finset Label) (x : Label → M) (v : M) (n : ℕ) :
    ∑ i, repeated s x v i ^ n = (∑ i ∈ s, x i ^ n) + (sᶜ.card : M)*v^n := by
  rw [← sum_add_sum_compl s]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [repeated,if_pos hi]
  · rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun i hi => by rw [repeated,if_neg (mem_compl.mp hi)]

theorem repeated_card (s : Finset Label) : (s.card : M) + sᶜ.card = 7 := by
  rw [← Nat.cast_add,card_add_card_compl,show Fintype.card Label = 7 from rfl,Nat.cast_ofNat]

theorem repeated_conditions [CharZero M] (h : Centered (repeated s x v)) :
    (sᶜ.card : M)*((s.card : M)*v-(∑ i ∈ s, x i))^2 =
      -7*((s.card : M)*(∑ i ∈ s, x i^2)-(∑ i ∈ s, x i)^2) ∧
    obstruction (s.card : M) sᶜ.card (∑ i ∈ s, x i) (∑ i ∈ s, x i^2)
      (∑ i ∈ s, x i^3) = 0 := by
  have ha := repeated_sum s x v 1
  simp only [pow_one] at ha
  rw [Centered,ha,repeated_sum,repeated_sum] at h
  exact ⟨block_second (repeated_card s) h.1,block_obstruction (repeated_card s) h.1 h.2⟩

theorem finite_centered [CharZero M] (hs : 0 < s.card) (hr : 0 < sᶜ.card) (x : Label → M) :
    Set.Finite {v | Centered (repeated s x v)} := by
  classical
  by_cases he : ∃ v, Centered (repeated s x v)
  · obtain ⟨u,hu⟩ := he
    have hk : (s.card : M) ≠ 0 := by exact_mod_cast hs.ne'
    have hm : (sᶜ.card : M) ≠ 0 := by exact_mod_cast hr.ne'
    let A := ∑ i ∈ s, x i
    apply ((Set.finite_singleton u).insert ((2*A-(s.card : M)*u)/s.card)).subset
    intro v hv
    have hh := mul_left_cancel₀ hm ((repeated_conditions hv).1.trans (repeated_conditions hu).1.symm)
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hh with ha|ha
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr
        (mul_left_cancel₀ hk (sub_left_inj.mp ha)))
    · apply Set.mem_insert_iff.mpr
      left
      apply (eq_div_iff hk).mpr
      unfold A
      linear_combination ha
  · rw [Set.eq_empty_of_forall_notMem (s := {v | Centered (repeated s x v)}) (not_exists.mp he)]
    exact Set.finite_empty

end Septic
