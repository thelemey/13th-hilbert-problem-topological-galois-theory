import Septic.NinetySpectrum

/-! Записка 52. §4. Равенство степенных сумм определяет кратности и перестановку списка. -/
namespace Septic.Ninety
open Finset Matrix Module
open Equiv Equiv.Perm
namespace Hodge
variable {k : Type} [Field k] {s : k}

open scoped Classical
variable {ι : Type} [Fintype ι] {f g : ι → k}

theorem filtered_powers (h : ∀ n : ℕ, ∑ i, f i ^ n = ∑ i, g i ^ n)
    (S : Finset k) (n : ℕ) :
    ∑ i, (f i)^n * ∏ x ∈ S, (f i - x) = ∑ i, (g i)^n * ∏ x ∈ S, (g i - x) := by
  induction S using Finset.induction_on generalizing n with
  | empty => simpa using h n
  | @insert a S ha ih =>
    have he (v : k) : v^n * ∏ x ∈ insert a S, (v-x) =
        v^(n+1)*(∏ x ∈ S, (v-x)) - v^n*(∏ x ∈ S, (v-x))*a := by
      rw [prod_insert ha,pow_succ]
      ring
    simp only [he,sum_sub_distrib,← sum_mul,ih]

theorem single_fiber (S : Finset k) (a : k) (f : ι → k) (hf : ∀ i, f i ∈ S) :
    ∑ i, ∏ x ∈ S.erase a, (f i - x) =
      (Fintype.card {i // f i = a} : k) * ∏ x ∈ S.erase a, (a-x) := by
  have he (i : ι) : (∏ x ∈ S.erase a, (f i - x)) =
      if f i = a then ∏ x ∈ S.erase a, (a-x) else 0 := by
    split_ifs with h
    · rw [h]
    exact Finset.prod_eq_zero (mem_erase.mpr ⟨h,hf i⟩) (sub_self _)
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul,Fintype.card_subtype]

theorem permute_by_powers [CharZero k] (h : ∀ n : ℕ, ∑ i, f i ^ n = ∑ i, g i ^ n) :
    ∃ p : Perm ι, ∀ i, f (p i) = g i := by
  let S := univ.image f ∪ univ.image g
  have he (a : k) : Fintype.card {i // g i = a} = Fintype.card {i // f i = a} := by
    have hh := filtered_powers h (S.erase a) 0
    simp only [pow_zero,one_mul] at hh
    rw [single_fiber S a f (fun i => mem_union_left _ (mem_image_of_mem f (mem_univ i))),
        single_fiber S a g (fun i => mem_union_right _ (mem_image_of_mem g (mem_univ i)))] at hh
    have hn : (∏ x ∈ S.erase a, (a-x)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun x hx => sub_ne_zero.mpr (mem_erase.mp hx).1.symm)
    exact Nat.cast_injective (mul_right_cancel₀ hn hh.symm)
  let e (a : k) := Fintype.equivOfCardEq (he a)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

end Hodge

end Septic.Ninety
