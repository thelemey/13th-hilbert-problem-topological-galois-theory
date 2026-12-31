import Septic.CurveIndexJetSeparator

/-! Записка 04. §7, лемма 4. Произвольный первый джет при фиксированной степени на карте w = 1. -/
namespace Septic.CurveIndex
open Finset MvPolynomial
open scoped Classical
variable {k J H : Type} [Field k] {w : J} {x y : J → k} {m : ℕ}
variable [Fintype J]

theorem jet_correction (hx : x w = 1) (a : k) (v : J → k) :
    ∃ p : MvPolynomial J k, p.IsHomogeneous 1 ∧ eval x p = a ∧
      ∀ j, j ≠ w → eval x (pderiv j p) = v j := by
  let L (i : J) : MvPolynomial J k := C (v i) * (X i - C (x i) * X w)
  have hl (i) : (L i).IsHomogeneous 1 :=
    ((isHomogeneous_X k i).sub (isHomogeneous_C_mul_X _ w)).C_mul _
  refine ⟨C a * X w + ∑ i, L i,
    (isHomogeneous_C_mul_X a w).add (IsHomogeneous.sum _ L _ (fun i _ => hl i)),?_,?_⟩
  · simp [L,hx]
  intro j hj
  have he (i) : eval x (pderiv j (L i)) = if i = j then v j else 0 := by
    by_cases h : i = j
    · subst i
      simp only [L,pderiv_C_mul,map_sub,pderiv_X_self,pderiv_X_of_ne hj.symm,
        mul_zero,sub_zero,mul_one,eval_C,if_true]
    simp only [L,pderiv_C_mul,map_sub,pderiv_X_of_ne h,pderiv_X_of_ne hj.symm,mul_zero,
      sub_zero,map_zero,if_neg h]
  simp only [map_add,map_sum,pderiv_C_mul,pderiv_X_of_ne hj.symm,mul_zero,zero_add,he]
  simp

theorem interpolate_jet [Fintype H] (hx : x w = 1) {z : H → J → k}
    (hz : ∀ i, z i w = 1) (he : ∀ i, x ≠ z i) (m : ℕ) (a : k) (v : J → k) :
    ∃ p : MvPolynomial J k, p.IsHomogeneous (Fintype.card H*2 + m + 1) ∧ eval x p = a ∧
      (∀ j, j ≠ w → eval x (pderiv j p) = v j) ∧
      ∀ i, eval (z i) p = 0 ∧ ∀ j, eval (z i) (pderiv j p) = 0 := by
  obtain ⟨Q,hQ,hx',hz'⟩ := jet_separator hx hz he m
  obtain ⟨L,hL,h₀,h₁⟩ := jet_correction hx a (fun i => v i - eval x (pderiv i Q) * a)
  refine ⟨Q * L,hQ.mul hL,by rw [map_mul,hx',h₀,one_mul],?_,fun i => ⟨?_,fun j => ?_⟩⟩
  · intro j hj
    rw [pderiv_mul,map_add,map_mul,map_mul,hx',h₀,h₁ j hj,one_mul,add_comm,sub_add_cancel]
  · rw [map_mul,(hz' i).1,zero_mul]
  rw [pderiv_mul,map_add,map_mul,map_mul,(hz' i).1,(hz' i).2,zero_mul,zero_mul,zero_add]

end Septic.CurveIndex
