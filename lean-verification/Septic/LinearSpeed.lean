import Septic.MovingNormals
import Septic.SimplePoles
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Записка 49, предложение 3. Из тождества в независимых скоростях
извлекаем все линейные члены. Любой ненулевой функционал, убивающий
1 и t, охватывает как минимум три различные метки. -/
namespace Septic.Control
open Finset MvPolynomial
variable {M N : Type} [Field M] [Field N] [Algebra M N]
    {t c : Label → M} {v u : Label → N}

theorem first_order (hi : AlgebraicIndependent M v)
    (hu : ∀ i, AtRest v (u i) (c i)) (he : ∑ i, v i*u i = 0) : ∀ i, c i = 0 := by
  choose p hp h0 using hu
  have hh : ∑ i, X i*p i = 0 := hi.eq_zero_of_aeval_eq_zero _
    (by simpa only [map_sum,map_mul,aeval_X,hp] using he)
  intro j
  have hg := congrArg (fun q => eval (0 : Label → M) (pderiv j q)) hh
  rw [← h0 j]
  simpa [map_sum,pderiv_mul,pderiv_X,Pi.single_apply,ite_mul,mul_ite,apply_ite] using hg

theorem another (hc : ∑ i, c i = 0) {i : Label} (hi : c i ≠ 0) :
    ∃ j, j ≠ i ∧ c j ≠ 0 := by
  by_contra! h
  rw [sum_eq_single i (fun j _ hj => h j hj) (by simp)] at hc
  exact hi hc

theorem three_support (ht : Function.Injective t) (hn : c ≠ 0)
    (hc : ∑ i, c i = 0) (hm : ∑ i, c i*t i = 0) :
    ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ c i ≠ 0 ∧ c j ≠ 0 ∧ c l ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨j,hji,hj⟩ := another hc hi
  have he : ∑ i, c i*(t i-t j) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hm,hc,zero_mul,sub_zero]
  obtain ⟨l,hli,hl⟩ := another (c := fun a => c a*(t a-t j)) he
    (i := i) (mul_ne_zero hi (sub_ne_zero.mpr (ht.ne hji.symm)))
  exact ⟨i,j,l,hji.symm,hli.symm,fun heq => hl (by rw [heq,sub_self,mul_zero]),
    hi,hj,left_ne_zero_of_mul hl⟩

end Septic.Control
