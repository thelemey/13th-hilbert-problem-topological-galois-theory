import Septic.ShiftProducts
import Septic.GenericShift
import Septic.MovingFraction

/-! Записка 44, §5. Каждый знаменатель даёт свой простой нуль.
Множители числителей лежат в поле коэффициентов и ненулевые. -/
namespace Septic
open Polynomial Finset IntermediateField
open scoped IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M] {p q : M} {t : Label → F}

theorem weighted_classes (hq : Transcendental F q) (ht : Function.Injective t)
    {b : Label → F} (hb : ∀ i, b i ≠ 0) :
    IndependentSquares (fun i => algebraMap F F⟮q⟯ (b i) / shiftFactor q (t i)) := by
  intro s hs
  obtain ⟨i,hi⟩ := hs
  rw [prod_div_distrib,← map_prod]
  set m := ∏ j ∈ s, b j
  have hm : m ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hb j
  let P := ∏ j ∈ s, (C (t j) - X)
  have he : rootMultiplicity (t i) (P*C m) = 1 := by
    unfold P
    rw [← mul_prod_erase s (fun j => C (t j)-X) hi,mul_assoc]
    apply simple_linear
    simp only [eval_mul,eval_prod,eval_sub,eval_X,eval_C]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (ht.ne (mem_erase.mp hj).1)) hm
  rintro ⟨r,hr⟩
  let u := shiftProduct q t s
  have hh : algebraMap F F⟮q⟯ m = r*r*u := (div_eq_iff (shiftProduct_ne hq t s)).mp hr
  apply simple_odd hq he (r := ((r*u : F⟮q⟯) : M)) (r*u).property
  rw [map_mul,show aeval q P = F⟮q⟯.val u from shiftProduct_eval q t s,aeval_C]
  change F⟮q⟯.val u * F⟮q⟯.val (algebraMap F F⟮q⟯ m) =
    F⟮q⟯.val (r*u)*F⟮q⟯.val (r*u)
  rw [← map_mul,← map_mul,hh]
  congr 1
  ring

theorem branch_classes (hp : Transcendental F p) (hq : Transcendental F⟮p⟯ q)
    (ht : Function.Injective t) :
    ∃ a : Label → F⟮p⟯⟮q⟯, IndependentSquares a ∧
      ∀ i, algebraMap F⟮p⟯⟮q⟯ M (a i) = moving p q (algebraMap F M (t i)) := by
  let b := shiftFactor p ∘ t
  have hb (i) : b i ≠ 0 := by
    intro he
    have hz : algebraMap F M (t i)-p = 0 := congrArg F⟮p⟯.val he
    rw [← sub_eq_zero.mp hz] at hp
    exact hp (isAlgebraic_algebraMap _)
  have hu := (algebraMap F F⟮p⟯).injective.comp ht
  refine ⟨_,weighted_classes hq hu hb,fun i => ?_⟩
  rw [map_div₀]
  rfl

end Septic
