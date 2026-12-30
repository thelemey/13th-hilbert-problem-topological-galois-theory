import Septic.QuarticMotionMoments

/-! Записка 62. §5. Интерполяция с весами, зависящими от метки, даёт нулевые суммы по блокам. -/
namespace Septic.QuarticMotion
open Polynomial
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}

variable {d : Label → M}

def BlockSums (x d : Label → M) : Prop :=
  ∀ a : M, ∑ i ∈ univ.filter (fun i => x i = a), d i = 0

theorem weighted_product (s : Finset M) (h : ∀ j : ℕ, j ≤ s.card → ∑ i, d i * x i ^ j = 0) :
    ∑ i, d i * ∏ a ∈ s, (x i - a) = 0 := by
  induction s using Finset.induction_on generalizing d with
  | empty => simpa using h 0 (Nat.zero_le _)
  | insert a s ha ih =>
    rw [card_insert_of_notMem ha] at h
    simp only [prod_insert ha,← mul_assoc]
    apply ih (d:=fun i => d i * (x i-a))
    intro j hj
    have he (i : Label) : d i * (x i-a) * x i^j = d i * x i^(j+1) - a * (d i * x i^j) := by
      ring
    simp only [he,sum_sub_distrib,← mul_sum,h (j+1) (by omega),h j (by omega),mul_zero,sub_zero]

theorem block_moments (h : ∀ j : ℕ, j < (univ.image x).card → ∑ i, d i * x i ^ j = 0) :
    BlockSums x d := by
  intro a
  by_cases ha : a ∈ univ.image x
  · let T := (univ.image x).erase a
    have he := weighted_product T (fun j hj => h j (hj.trans_lt (card_erase_lt_of_mem ha)))
    have hn : (∏ t ∈ T, (a-t)) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun _ ht => sub_ne_zero.mpr (mem_erase.mp ht).1.symm)
    apply mul_right_cancel₀ hn
    rw [zero_mul,← he,sum_mul,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : x i = a
    · simp [hi]
    have hm : x i ∈ T := mem_erase.mpr ⟨hi,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
    rw [if_neg hi,prod_eq_zero hm (sub_self _),mul_zero]
  have hh (i : Label) : x i ≠ a := fun e => ha (mem_image.mpr ⟨i,mem_univ _,e⟩)
  simp [hh]

theorem BlockSums.multiply (h : BlockSums x d) (p : M → M) :
    BlockSums x (fun i => d i * p (x i)) := by
  intro a
  rw [← zero_mul (p a),← h a,sum_mul]
  exact sum_congr rfl fun i hi => by simp only [(mem_filter.mp hi).2]

end Septic.QuarticMotion
