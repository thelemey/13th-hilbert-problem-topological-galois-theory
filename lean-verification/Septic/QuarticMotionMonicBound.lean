import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! Записка 62. §9. Единая граница модуля корней специализаций монического многочлена. -/
namespace Septic.QuarticMotion
open Polynomial Finset
open scoped Classical NNReal
variable {R S Y : Type} [CommRing R] [CommRing S]

theorem monic_uniform {p : R[X]} (hp : p.Monic) (φ : Y → R →+* ℂ)
    (hb : ∀ a, ∃ B : ℝ≥0, ∀ y, ‖φ y a‖₊ ≤ B) :
    ∃ B : ℝ≥0, ∀ y, ∀ x : ℂ, (p.map (φ y)).IsRoot x → ‖x‖₊ ≤ B := by
  choose b h using hb
  refine ⟨(range p.natDegree).sup (fun n => b (p.coeff n)) + 1,?_⟩
  intro y x hx
  apply (hx.norm_lt_cauchyBound (hp.map (φ y)).ne_zero).le.trans
  rw [cauchyBound,(hp.map (φ y)).leadingCoeff,nnnorm_one,div_one,hp.natDegree_map]
  apply add_le_add_right
  apply Finset.sup_le
  intro n hn
  rw [coeff_map]
  exact (h _ _).trans (Finset.le_sup (f:=fun n => b (p.coeff n)) hn)

theorem integral_uniform [Algebra R S] {x : S} (hx : IsIntegral R x) (ψ : Y → S →+* ℂ)
    (hb : ∀ a : R, ∃ B : ℝ≥0, ∀ y, ‖ψ y (algebraMap R S a)‖₊ ≤ B) :
    ∃ B : ℝ≥0, ∀ y, ‖ψ y x‖₊ ≤ B := by
  obtain ⟨p,hp,he⟩ := hx
  obtain ⟨B,hB⟩ := monic_uniform hp (fun y => (ψ y).comp (algebraMap R S)) hb
  refine ⟨B,fun y => hB y _ ?_⟩
  rw [IsRoot.def,eval_map,← hom_eval₂]
  rw [he,map_zero]

end Septic.QuarticMotion
