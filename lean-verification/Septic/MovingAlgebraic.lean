import Septic.MovingPoint

/-! Записка 44, §3. Та же лемма после произвольного расширения поля.
Гамильтоновость вынуждает алгебраичность подвижной точки над полем
неподвижного блока. -/
namespace Septic
open Polynomial Finset IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M] [CharZero M]
    {s : Finset Label} {y : Label → M} {x : Label → F} {v z : M}

theorem centered_algebraic (hs : 2 ≤ s.card) (hr : s.card ≤ 6)
    (hy : ∀ i, IsAlgebraic F (y i)) (h : Centered (repeated s y v)) :
    IsAlgebraic F v := by
  let D := algebraicClosure F M
  have hm (i) : y i ∈ D := mem_algebraicClosure_iff.mpr (hy i)
  have hk : (s.card : M) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn : (sᶜ.card : M) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    rw [card_compl,show Fintype.card Label = 7 from rfl]; omega
  let A := ∑ i ∈ s, y i
  have ha : A ∈ D := D.sum_mem (fun i _ => hm i)
  have hb : (∑ i ∈ s, y i^2) ∈ D := D.sum_mem (fun i _ => by rw [pow_two]; exact D.mul_mem (hm i) (hm i))
  have hu : (s.card : M)*v-A ∈ D := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    apply mem_algebraicClosure_iff.mp
    have he := (repeated_conditions h).1
    rw [show ((s.card : M)*v-A)^2 = -7*((s.card : M)*(∑ i ∈ s, y i^2)-A^2)/sᶜ.card from
      (eq_div_iff hn).mpr (by rw [mul_comm]; exact he)]
    exact D.div_mem (D.mul_mem (D.neg_mem (by norm_cast; exact D.natCast_mem 7))
      (D.sub_mem (D.mul_mem (D.natCast_mem _) hb) (by rw [pow_two]; exact D.mul_mem ha ha))) (D.natCast_mem _)
  have he : ((s.card : M)*v-A+A)/s.card = v := by rw [sub_add_cancel,mul_div_cancel_left₀ _ hk]
  exact mem_algebraicClosure_iff.mp (he ▸ D.div_mem (D.add_mem hu ha) (D.natCast_mem s.card))

theorem moving_algebraic [CharZero F] (hs : 2 ≤ s.card) (hr : s.card ≤ 6)
    (hx : Set.InjOn x ↑s) (h : Hamiltonian (repeated s (algebraMap F M ∘ x) v)) :
    IsAlgebraic F v := by
  rcases moving_pole h with hc|⟨z,hz,hc⟩
  · exact centered_algebraic hs hr (fun i => isAlgebraic_algebraMap _) hc
  have ha : IsAlgebraic F z := by
    refine ⟨polePolynomial s x,polePolynomial_ne_zero hs hx,?_⟩
    have he := moving_root hz hc
    rw [IsRoot,pole_evaluation] at he
    simpa only [polePolynomial,obstruction,deleted,pointsPolynomial,map_add,map_mul,
      map_sub,map_pow,map_sum,map_natCast,map_ofNat,map_prod,aeval_C,aeval_X,eval_prod,
      eval_X,eval_C,eval_sub,Function.comp_apply] using he
  have hb := centered_algebraic (F := F) hs hr (y := fun i =>
    (z-(algebraMap F M ∘ x) i)⁻¹)
    (fun i => (ha.sub (isAlgebraic_algebraMap _)).inv) hc
  simpa only [inv_inv,sub_sub_cancel] using ha.sub hb.inv

end Septic
