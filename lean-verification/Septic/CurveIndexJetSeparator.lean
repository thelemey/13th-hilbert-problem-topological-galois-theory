import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Записка 04. §7, лемма 4. Однородные разделители с нулевым первым джетом на заданном конечном семействе. -/
namespace Septic.CurveIndex
open Finset MvPolynomial
open scoped Classical
variable {k J H : Type} [Field k] {w : J} {x y : J → k} {m : ℕ}

theorem jet_linear (hx : x w = 1) (hy : y w = 1) (he : x ≠ y) :
    ∃ p : MvPolynomial J k, p.IsHomogeneous 1 ∧ eval x p = 1 ∧ eval y p = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  refine ⟨C ((x i - y i)⁻¹) * (X i - C (y i) * X w),
    ((isHomogeneous_X k i).sub (isHomogeneous_C_mul_X _ w)).C_mul _,?_,?_⟩
  · simp [hx,inv_mul_cancel₀ (sub_ne_zero.mpr hi)]
  simp [hy]

theorem jet_separator [Fintype H] (hx : x w = 1) {z : H → J → k}
    (hz : ∀ i, z i w = 1) (he : ∀ i, x ≠ z i) (m : ℕ) :
    ∃ p : MvPolynomial J k, p.IsHomogeneous (Fintype.card H*2 + m) ∧ eval x p = 1 ∧
      ∀ i, eval (z i) p = 0 ∧ ∀ j, eval (z i) (pderiv j p) = 0 := by
  choose L hl hL hd using fun i => jet_linear hx (hz i) (he i)
  let Q := ∏ i, L i
  have hh : Q.IsHomogeneous (Fintype.card H) := by
    simpa using IsHomogeneous.prod univ L (fun _ => 1) (fun i _ => hl i)
  have hq (i) : eval (z i) Q = 0 := by
    rw [show Q = ∏ i, L i from rfl,map_prod]
    exact Finset.prod_eq_zero (mem_univ i) (hd i)
  refine ⟨Q ^ 2 * X w ^ m,(hh.pow _).mul (isHomogeneous_X_pow _ _),?_,fun i => ⟨?_,fun j => ?_⟩⟩
  · simp [Q,hL,hx]
  · simp [hq]
  rw [pderiv_mul,pderiv_pow]
  simp [hq]

end Septic.CurveIndex
