import Septic.QuarticMotionSeriesLayer
import Mathlib.RingTheory.Localization.FractionRing

/-! Записка 62. §9. Вычет дроби по начальным формам не зависит от представления. -/
namespace Septic.QuarticMotion
open MvPowerSeries Finset
open scoped Classical ENat
variable {k : Type} [Field k] {p q : ℕ} {f g : MvPowerSeries (Fin 3) k}
variable {P : Type} [Field P] [Algebra k P] {φ : MvPolynomial (Fin 3) k →ₐ[k] P}

abbrev LocalFrac (k : Type) [Field k] := FractionRing (MvPowerSeries (Fin 3) k)

noncomputable abbrev intoLocal (k : Type) [Field k] :=
  algebraMap (MvPowerSeries (Fin 3) k) (LocalFrac k)

def SeriesValue (φ : MvPolynomial (Fin 3) k →ₐ[k] P) (x : LocalFrac k) (a : P) :=
  ∃ (n : ℕ) (f g : MvPowerSeries (Fin 3) k), n ≤ f.order ∧ n ≤ g.order ∧
    φ (piece n g) ≠ 0 ∧ x * intoLocal k g = intoLocal k f ∧
    φ (piece n f) = a * φ (piece n g)

variable {x y : LocalFrac k} {a b : P}

theorem SeriesValue.unique (h : SeriesValue φ x a) (h' : SeriesValue φ x b) : a = b := by
  obtain ⟨p,f,g,hf,hg,h₁,hx,he⟩ := h
  obtain ⟨q,c,d,hc,hd,h₂,hy,hu⟩ := h'
  have hm : f*d = c*g := by
    apply IsFractionRing.injective _ (LocalFrac k)
    change intoLocal k (f*d) = intoLocal k (c*g)
    rw [map_mul,map_mul,← hx,← hy]
    ac_rfl
  have hh := congrArg (fun z => φ (piece (p+q) z)) hm
  dsimp only at hh
  rw [series_piece_mul hf hd,add_comm p q,series_piece_mul hc hg,map_mul,map_mul,he,hu] at hh
  apply mul_right_cancel₀ (mul_ne_zero h₁ h₂)
  rw [← mul_assoc,hh]
  ac_rfl

theorem SeriesValue.constant (φ : MvPolynomial (Fin 3) k →ₐ[k] P) (c : k) :
    SeriesValue φ (intoLocal k (C c)) (algebraMap k P c) := by
  refine ⟨0,C c,C 1,by simp,by simp,?_,by rw [map_one,map_one,mul_one],?_⟩
  · rw [piece_constant,map_one,map_one]
    exact one_ne_zero
  rw [piece_constant,piece_constant,map_one,map_one,mul_one]
  exact φ.commutes c

theorem SeriesValue.zero (φ : MvPolynomial (Fin 3) k →ₐ[k] P) : SeriesValue φ 0 0 := by
  simpa only [map_zero] using constant φ 0

theorem SeriesValue.one (φ : MvPolynomial (Fin 3) k →ₐ[k] P) : SeriesValue φ 1 1 := by
  simpa only [map_one] using constant φ 1

end Septic.QuarticMotion
