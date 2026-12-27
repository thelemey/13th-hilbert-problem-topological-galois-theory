import Septic.SignOrder

/-! Записка 45, §§3–4. В конечной локальной карте определитель
обратим вне диагонали. -/
namespace Septic
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {a b c x y z s p q : M} {A B C X Y Z : Resid v.valuationSubring}

theorem sign_off_diagonal
    (ha : Reduces v.valuationSubring a A) (hb : Reduces v.valuationSubring b B)
    (hc : Reduces v.valuationSubring c C) (hx : Reduces v.valuationSubring x X)
    (hy : Reduces v.valuationSubring y Y) (hz : Reduces v.valuationSubring z Z)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    (ex : x^2 = s*((a-p)*(a-q))) (ey : y^2 = s*((b-p)*(b-q)))
    (ez : z^2 = s*((c-p)*(c-q))) (hs : v s = 1) (hp : v (p-q) = 1) :
    v (signDet a b c x y z) = 1 := by
  have he := congrArg v (sign_product ex ey ez)
  simp only [map_mul,map_pow,hs,hp,(ha.sub hb).val_eq (sub_ne_zero.mpr hab),
    (ha.sub hc).val_eq (sub_ne_zero.mpr hac),(hb.sub hc).val_eq (sub_ne_zero.mpr hbc),
    one_pow,mul_one] at he
  have h₁ := (reduces_signDet ha hb hc hx.negative hy hz).val_le
  have h₂ := (reduces_signDet ha hb hc hx hy.negative hz).val_le
  have h₃ := (reduces_signDet ha hb hc hx.negative hy.negative hz).val_le
  refine le_antisymm (reduces_signDet ha hb hc hx hy hz).val_le ?_
  have hl {m n : ℤᵐ⁰} (hn : n ≤ 1) : m*n ≤ m := by
    simpa using mul_le_mul_of_nonneg_left hn (WithZero.zero_le m)
  exact he.ge.trans (((hl h₃).trans (hl h₂)).trans (hl h₁))

end Septic
