import Septic.DiscriminantRational

/-! Записка 61, §§4–5. Дискриминант в виде произведения
по неупорядоченным парам корней приведённого многочлена. -/
namespace Septic.Motions
open Polynomial Finset
variable {k M A : Type} [Field k] [Field M] [Field A]
    [Algebra k M] [Algebra k A] [Algebra M A]
    {D : Derivation k M M} {d : Derivation k A A} {n : ℕ} {y : Fin n → A}

noncomputable def pairProduct (y : Fin n → A) : A :=
  ∏ i, ∏ j ∈ Ioi i, (y i - y j)^2

theorem pairProduct_ne : pairProduct y ≠ 0 ↔ Function.Injective y := by
  simp only [pairProduct,prod_ne_zero_iff,mem_univ,true_implies,mem_Ioi,
    ne_eq,pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0),sub_eq_zero]
  constructor
  · intro h i j he
    rcases lt_trichotomy i j with hl|hl|hl
    · exact (h i j hl he).elim
    · exact hl
    · exact (h j i hl he.symm).elim
  exact fun h i j hij he => hij.ne (h he)

theorem stationary_product (hy : ∀ i, d (y i) = 0) : d (pairProduct y) = 0 := by
  change pairProduct y ∈ constants d
  exact (constants d).prod_mem fun i _ => (constants d).prod_mem fun j _ =>
    pow_mem (sub_mem (show y i ∈ constants d from hy i)
      (show y j ∈ constants d from hy j)) _

theorem discriminant_minpoly [CharZero M] (h : ExtendsDerivation D d)
    {b : A} (hb : IsIntegral M b) (hd : d b = 0)
    (hy : ∀ i, aeval (y i) (minpoly M b) = 0) (hi : Function.Injective y) :
    d (pairProduct y) = 0 ∧ pairProduct y ≠ 0 := by
  refine ⟨stationary_product ?_,pairProduct_ne.mpr hi⟩
  exact fun i => invariant_root h (minpoly.ne_zero hb) (invariant_minpoly h hb hd) (hy i)

end Septic.Motions
