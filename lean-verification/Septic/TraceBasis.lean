import Septic.CenteredOrbit

/-! Записка 42, §2. Базис бесследовых элементов в расширении
степени семь. Достаточно любого элемента вне основания. -/
namespace Septic
open Module IntermediateField
open scoped IntermediateField

variable (E : Type) [Field E] {A : Type} [Field A] [Algebra E A]

noncomputable abbrev TraceFree (E A : Type) [Field E] [Field A] [Algebra E A] :=
  LinearMap.ker (Algebra.trace E A)

variable [CharZero E] [FiniteDimensional E A]

theorem trace_free_rank (ha : finrank E A = 7) : finrank E (TraceFree E A) = 6 := by
  have hs : Function.Surjective (Algebra.trace E A) := by
    intro x
    refine ⟨algebraMap E A (x/7),?_⟩
    rw [Algebra.trace_algebraMap,nsmul_eq_mul,ha]
    norm_num
    exact mul_div_cancel₀ _ (by norm_num : (7 : E) ≠ 0)
  have hh := (Algebra.trace E A).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self,ha] at hh
  exact Nat.add_left_cancel (hh.trans (show 7 = 1+6 from rfl))

noncomputable def centeredPower (x : A) (i : Fin 6) : TraceFree E A :=
  ⟨_,LinearMap.mem_ker.mpr (centered_trace E (x^(i.val+1)))⟩

omit [CharZero E] in
theorem generates_seven (ha : finrank E A = 7) {x : A}
    (hx : x ∉ (⊥ : IntermediateField E A)) : (minpoly E x).natDegree = 7 := by
  letI := IntermediateField.isSimpleOrder_of_finrank_prime E A (ha.symm ▸ Nat.prime_seven)
  have he : E⟮x⟯ = ⊤ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top E⟮x⟯ with h|h
    · exact (hx (h ▸ mem_adjoin_simple_self E x)).elim
    · exact h
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite E x),he,
    IntermediateField.finrank_top',ha]

theorem centeredPower_independent (ha : finrank E A = 7) {x : A}
    (hx : x ∉ (⊥ : IntermediateField E A)) : LinearIndependent E (centeredPower E x) := by
  have hi := linearIndependent_pow (K := E) x
  rw [generates_seven E ha hx] at hi
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he := congrArg (TraceFree E A).subtype hc
  change (TraceFree E A).subtype (∑ j, c j • centeredPower E x j) = _ at he
  rw [map_sum,map_zero] at he
  let b (j : Fin 6) := average E (x ^ (j.val+1))
  have hs : (∑ j, c j • x^(j.val+1)) = algebraMap E A (∑ j, c j * b j) := by
    rw [map_sum]
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) he
    rw [map_mul,Algebra.smul_def]
    change _ = c j • (x^(j.val+1) - algebraMap E A (b j))
    rw [Algebra.smul_def,mul_sub]
  let w : Fin 7 → E := Fin.cons (-(∑ j, c j * b j)) c
  have hw : ∑ j : Fin 7, w j • x^j.val = 0 := by
    rw [Fin.sum_univ_succ]
    change (-(∑ j, c j*b j)) • x^0 + (∑ j, c j • x^(j.val+1)) = 0
    rw [hs,Algebra.smul_def,pow_zero,mul_one,map_neg,neg_add_cancel]
  exact Fintype.linearIndependent_iff.mp hi w hw i.succ

theorem centered_basis (ha : finrank E A = 7) {x : A}
    (hx : x ∉ (⊥ : IntermediateField E A)) :
    ∃ v : Basis (Fin 6) E (TraceFree E A), ∀ i,
      (v i : A) = x^(i.val+1) - algebraMap E A (Algebra.trace E A (x^(i.val+1)) / 7) := by
  have hi := centeredPower_independent E ha hx
  have he : Fintype.card (Fin 6) = finrank E (TraceFree E A) := by
    rw [trace_free_rank E ha,Fintype.card_fin]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hi he,?_⟩
  intro i
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  change x^(i.val+1) - algebraMap E A (average E _) = _
  rw [average,ha]
  norm_num

end Septic
