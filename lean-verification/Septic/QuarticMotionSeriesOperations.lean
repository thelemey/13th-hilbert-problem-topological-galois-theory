import Septic.QuarticMotionSeriesValue

/-! Записка 62. §9. Совместимость вычетов формальных дробей с операциями поля. -/
namespace Septic.QuarticMotion
open MvPowerSeries Finset
open scoped Classical ENat
variable {k : Type} [Field k] {p q : ℕ} {f g : MvPowerSeries (Fin 3) k}
variable {P : Type} [Field P] [Algebra k P] {φ : MvPolynomial (Fin 3) k →ₐ[k] P}
variable {x y : LocalFrac k} {a b : P}

theorem order_product (hf : p ≤ f.order) (hg : q ≤ g.order) :
    (↑(p + q) : ℕ∞) ≤ (f*g).order := by
  rw [Nat.cast_add,order_mul]
  exact add_le_add hf hg

namespace SeriesValue

theorem neg (h : SeriesValue φ x a) : SeriesValue φ (-x) (-a) := by
  obtain ⟨p,f,g,hf,hg,h₁,hx,he⟩ := h
  exact ⟨p,-f,g,by rwa [order_neg],hg,h₁,by rw [neg_mul,hx,map_neg],
    by rw [piece_neg,map_neg,he,neg_mul]⟩

theorem mul (h : SeriesValue φ x a) (h' : SeriesValue φ y b) :
    SeriesValue φ (x*y) (a*b) := by
  obtain ⟨p,f,g,hf,hg,h₁,hx,he⟩ := h
  obtain ⟨q,c,d,hc,hd,h₂,hy,hu⟩ := h'
  refine ⟨p+q,f*c,g*d,order_product hf hc,order_product hg hd,?_,?_,?_⟩
  · rw [series_piece_mul hg hd,map_mul]
    exact mul_ne_zero h₁ h₂
  · rw [map_mul,map_mul,← hx,← hy]
    ac_rfl
  rw [series_piece_mul hf hc,series_piece_mul hg hd,map_mul,map_mul,he,hu]
  ac_rfl

theorem add (h : SeriesValue φ x a) (h' : SeriesValue φ y b) :
    SeriesValue φ (x+y) (a+b) := by
  obtain ⟨p,f,g,hf,hg,h₁,hx,he⟩ := h
  obtain ⟨q,c,d,hc,hd,h₂,hy,hu⟩ := h'
  refine ⟨p+q,f*d+g*c,g*d,le_trans (le_min (order_product hf hd) (order_product hg hc))
    min_order_le_add,order_product hg hd,?_,?_,?_⟩
  · rw [series_piece_mul hg hd,map_mul]
    exact mul_ne_zero h₁ h₂
  · rw [map_mul,map_add,map_mul,map_mul,← hx,← hy,add_mul]
    congr 1 <;> ac_rfl
  rw [piece_add,series_piece_mul hf hd,series_piece_mul hg hc,series_piece_mul hg hd,map_add,map_mul,map_mul,
    map_mul,he,hu,add_mul]
  congr 1 <;> ac_rfl

theorem inv (h : SeriesValue φ x a) (ha : a ≠ 0) : SeriesValue φ x⁻¹ a⁻¹ := by
  have hn : x ≠ 0 := by
    rintro rfl
    exact ha (h.unique (zero φ))
  obtain ⟨p,f,g,hf,hg,h₁,hx,he⟩ := h
  refine ⟨p,g,f,hg,hf,by rw [he]; exact mul_ne_zero ha h₁,?_,?_⟩
  · rw [← hx,inv_mul_cancel_left₀ hn]
  rw [he,inv_mul_cancel_left₀ ha]

end SeriesValue

end Septic.QuarticMotion
