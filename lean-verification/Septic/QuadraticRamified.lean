import Septic.QuadraticTriple

/-! Записка 51. В разветвлённом случае обычные полюса имеют порядок не меньше половины m. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}
variable {k : Type} [Field k] [Algebra k M]
namespace DegreeTwo
variable {R : DegreeTwo M}

theorem beta_ne (h : R.A = 0) : R.B ≠ 0 := by
  intro hn
  apply (show R.det ≠ 0 from R.res)
  rw [det,h,hn]
  ring

theorem upper (h : Good v R) (hA : R.A = 0) (hab : (a-b)*R.pol a b ≠ 0)
    (hac : (a-c)*R.pol a c ≠ 0) (hbc : b-c ≠ 0)
    (ha : (poleOrder v a : ℤ) = n) (hb : n ≤ (poleOrder v b : ℤ)) (hc : n ≤ (poleOrder v c : ℤ))
    (hu : diagonalOrder v a b = n) (hw : diagonalOrder v a c = n) (hz : diagonalOrder v b c = n)
    (h₁ : m ≤ diagonalOrder v a b + poleOrder v a + poleOrder v b + placeOrder v (R.pol a b))
    (h₂ : m ≤ diagonalOrder v a c + poleOrder v a + poleOrder v c + placeOrder v (R.pol a c)) :
    m ≤ 2*n := by
  have he := R.pol_sub a b c
  rw [hA,zero_mul,zero_add] at he
  have hn := beta_ne hA
  have hh := sub_bound (v:=v) (right_ne_zero_of_mul hab) (right_ne_zero_of_mul hac)
    (he.trans_ne (mul_ne_zero hbc hn))
  rw [he,order_mul v hbc hn,order_of_unit v (h.hB hn)] at hh
  unfold diagonalOrder at *
  rcases min_le_iff.mp hh with h'|h' <;> omega

theorem smaller (h : Good v R) (hA : R.A = 0) (hh : poleOrder v b < poleOrder v a) :
    placeOrder v (R.pol a b) = -(poleOrder v a : ℤ) := by
  have ha : 1 < v a := by
    by_contra! hz
    have hu := order_nonneg _ hz
    unfold poleOrder at hh
    omega
  have he : v b < v a := by
    by_contra! hz
    have hu := order_of_pole v ha
    have hw := ord_anti (v:=v) (show a ≠ 0 by rintro rfl;simp at ha)
      (show b ≠ 0 by rintro rfl;rw [map_zero] at hz;exact (zero_lt_one.trans ha).not_ge hz) hz
    unfold poleOrder at hh
    omega
  have hb := h.hB (beta_ne hA)
  have hw : v (R.pol a b) = v (R.B*a) := by
    apply v.map_eq_of_sub_lt
    rw [show R.pol a b - R.B*a = R.C+R.B*b by unfold pol;rw [hA];ring,
      map_mul,hb,one_mul]
    exact v.map_add_lt (h.hC.trans_lt ha) (by rwa [map_mul,hb,one_mul])
  rw [map_mul,hb,one_mul] at hw
  have hu := order_of_pole v ha
  have hf : placeOrder v (R.pol a b) = placeOrder v a := by rw [placeOrder,hw,placeOrder]
  unfold poleOrder
  omega


end DegreeTwo

end Septic.Parameters
