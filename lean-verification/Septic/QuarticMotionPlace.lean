import Septic.QuarticMotionMoving
import Septic.QuarticMotionLimit
import Septic.ParameterPlace

/-! Записка 62. §3. Для любой пары существует специализация, тривиальная на всём поле первых интегралов. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}
variable {i j : Label} {a b : M}

variable [CharZero M]

def Preserves (D : Derivation k M M) (V : ValuationSubring M) (r : constants D →+* Resid V) :=
  ∀ y : constants D, Reduces V y.val (r y)

theorem collision_place (hf : Family k 7 3 (septic a b z)) (hx : RootLabels a b z x)
    (hd : D ≠ 0) (hij : i ≠ j) :
    ∃ (V : ValuationSubring M) (r : constants D →+* Resid V) (c : M) (t : Label → Resid V),
      Preserves D V r ∧ (∀ l, Reduces V (c*x l) (t l)) ∧ t i = t j ∧ ∃ l, t l ≠ 0 := by
  obtain ⟨l,hl⟩ := pair_parameter hf hx hd hij
  obtain ⟨V,r,hr,he⟩ := parameter_place hl
  have hn : x l ≠ 0 := prod_ne_zero_iff.mp
    (show (∏ i, x i) ≠ 0 by rw [input_product hx];simp) l (mem_univ _)
  obtain ⟨c,t,_,ht,_,hu⟩ := (septic_hamilton hx).integral V ⟨l,hn⟩
  refine ⟨V,r,c,t,hr,ht,?_,hu⟩
  have hh := he.mul (ht l)
  have heq : (x j - x i) / x l * (c*x l) = c*x j - c*x i := by
    rw [← mul_assoc,mul_right_comm,div_mul_cancel₀ _ hn,mul_comm,mul_sub]
  rw [heq,zero_mul] at hh
  exact (sub_eq_zero.mp (((ht j).sub (ht i)).unique hh)).symm

omit [CharZero M] in
theorem ratios {r : constants D →+* Resid V} (hr : Preserves D V r)
    {y : Label → M} (hy : ∀ l, D (y l) = 0) (hi : Function.Injective y) (hij : i ≠ j) :
    FixedRatios V y i j := by
  intro l
  have hh : (y l - y i) / (y j - y i) ∈ constants D :=
    (constants D).div_mem ((constants D).sub_mem (hy l) (hy i))
      ((constants D).sub_mem (hy j) (hy i))
  obtain ⟨b,hb,_⟩ := hr ⟨_,hh⟩
  change b.val = (y l - y i) / (y j - y i) at hb
  exact ⟨b,((eq_div_iff (sub_ne_zero.mpr (hi.ne hij.symm))).mp hb).symm⟩

omit [CharZero M] in
theorem ratios_affine {y : Label → M} (hy : FixedRatios V y i j) (hs : u ≠ 0)
    (hh : ∀ l, y l = u * x l + v) : FixedRatios V x i j := by
  intro l
  obtain ⟨r,hr⟩ := hy l
  refine ⟨r,mul_left_cancel₀ hs ?_⟩
  rw [hh,hh,hh] at hr
  linear_combination hr

end Septic.QuarticMotion
