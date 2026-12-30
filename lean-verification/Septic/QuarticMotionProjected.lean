import Septic.QuarticMotionJet
import Septic.QuarticMotionPlace
import Septic.MotionsNormalize

/-! Записка 62. §5. Сравнение первого непостоянного коэффициента со всеми нормированными отношениями. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {X : Label → M} {t : Label → k} {d : Label → Resid V}

open Motions
variable {D : Derivation k M M} {ρ : constants D →+* Resid V}

theorem projected_jet (h : ∀ i, Jet r c (X i) a (d i))
    (hρ : Preserves D V ρ) (hs : ∀ i, D (normed X 0 1 i) = 0)
    (hj : X 1 ≠ X 0) (hn : ∃ i, d i ≠ d 0) :
    d 1 - d 0 ≠ 0 ∧ Reduces V (c * (X 1-X 0)) (d 1-d 0) ∧
    ∀ i, d i - d 0 = (d 1 - d 0) * ρ ⟨normed X 0 1 i,hs i⟩ := by
  have hh (i : Label) : Reduces V (c * (X i-X 0)) (d i-d 0) := by
    have hu := ((h i).sub (h 0)).slope
    rwa [sub_self,map_zero,sub_zero] at hu
  have he (i : Label) : d i-d 0 = (d 1-d 0) * ρ ⟨normed X 0 1 i,hs i⟩ := by
    have ht := (hh 1).mul (hρ ⟨_,hs i⟩)
    change Reduces V (c * (X 1-X 0) * normed X 0 1 i) _ at ht
    have eq : c * (X 1-X 0) * normed X 0 1 i = c * (X i-X 0) := by
      rw [normed,mul_assoc,mul_div_cancel₀ _ (sub_ne_zero.mpr hj)]
    rw [eq] at ht
    exact (hh i).unique ht
  refine ⟨?_,hh 1,he⟩
  obtain ⟨i,hi⟩ := hn
  intro hz
  exact hi (sub_eq_zero.mp (by rw [he,hz,zero_mul]))

end Septic.QuarticMotion
