import Septic.BranchFiber
import Septic.RankTransport
import Septic.AlgebraicTransport

/-! Записка 45, §§2–3. Формула (1), семь квадратов и невозможность
двух постоянных функций ветвления при падении ранга. -/
namespace Septic.BranchFiber
open IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {y t : Label → M}
    {p q s : M}

theorem nonzero (h : BranchFiber y t p q s) (i : Label) : y i ≠ 0 := by
  intro he
  have hn := mul_ne_zero h.scale (div_ne_zero (h.left i) (h.right i))
  exact hn ((h.square i).symm.trans (by simp [he]))

theorem ratio (h : BranchFiber y t p q s) (i j : Label) :
    (y i / y j)^2 = ((t i-p)*(t j-q))/((t i-q)*(t j-p)) := by
  rw [div_pow,h.square,h.square,mul_div_mul_left _ _ h.scale,moving,moving,
    div_div_eq_mul_div]
  field_simp [h.left j,h.right i]

theorem seven_squares (h : BranchFiber y t p q s) (i : Label) :
    (y i*(t i-q))^2 = s*((t i-p)*(t i-q)) := by
  rw [mul_pow,h.square,moving]
  field_simp [h.right i]

theorem some_nonconstant (h : BranchFiber y t p q s)
    {D : IntermediateField k M} (hm : ∀ i, t i ∈ D)
    (hr : Algebra.trdeg k D < crossRank k y) :
    Transcendental D p ∨ Transcendental D q := by
  by_contra hn
  have hp : IsAlgebraic D p := Classical.byContradiction fun he => hn (.inl he)
  have hq : IsAlgebraic D q := Classical.byContradiction fun he => hn (.inr he)
  let L := algebraicClosure D M
  let z (i : Label) := (y 0)⁻¹*y i
  have hz (i) : z i ∈ L := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [show z i = y i / y 0 by rw [div_eq_mul_inv,mul_comm],h.ratio]
    have ha (j) := algebraic_mem_of (hm j)
    rw [div_eq_mul_inv]
    exact (((ha i).sub hp).mul ((ha 0).sub hq)).mul
      ((((ha i).sub hq).mul ((ha 0).sub hp)).inv)
  have he : crossField k z ≤ L.restrictScalars k :=
    (crossField_le k z).trans (adjoin_le_iff.mpr (by rintro _ ⟨i,rfl⟩; exact hz i))
  letI : FaithfulSMul D L :=
    (faithfulSMul_iff_algebraMap_injective D L).mpr (algebraMap D L).injective
  have hl : crossRank k z ≤ Algebra.trdeg k L :=
    trdeg_le_of_injective (inclusion he) (inclusion he).injective
  rw [← trdeg_add_eq k D (A := L),trdeg_eq_zero (R := D),add_zero] at hl
  have he' : crossRank k z = crossRank k y := crossRank_scale (inv_ne_zero (h.nonzero 0)) y
  exact hr.not_ge (he' ▸ hl)

end Septic.BranchFiber
