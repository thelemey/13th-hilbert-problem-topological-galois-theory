import Septic.QuarticMotionSeriesOperations
import Septic.Reduction

/-! Записка 62. §9. Кольцо нормирования порядка в начале формального диска. -/
namespace Septic.QuarticMotion
open MvPowerSeries Finset
open scoped Classical ENat
variable {k : Type} [Field k] {p q : ℕ} {f g : MvPowerSeries (Fin 3) k}
variable {P : Type} [Field P] [Algebra k P] {φ : MvPolynomial (Fin 3) k →ₐ[k] P}
variable {x y : LocalFrac k} {a b : P}

theorem into_local_ne (hg : g ≠ 0) : intoLocal k g ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg

namespace GeneralChart
variable (h : GeneralChart φ)
include h

theorem finite_ratio (hg : g ≠ 0) (hle : g.order ≤ f.order) :
    ∃ a, SeriesValue φ (intoLocal k f / intoLocal k g) a ∧
      (a ≠ 0 ↔ g.order = f.order) := by
  let n := g.order.toNat
  have hn : (n : ℕ∞) = g.order := ne_zero_iff_order_finite.mp hg
  have hh := (h.exact hn.le).mpr hn
  refine ⟨φ (piece n f) / φ (piece n g),⟨n,f,g,hn.trans_le hle,hn.le,hh,
    div_mul_cancel₀ _ (into_local_ne hg),(div_mul_cancel₀ _ hh).symm⟩,?_⟩
  rw [div_ne_zero_iff,and_iff_left hh,h.exact (hn.trans_le hle),hn]

theorem total (x : LocalFrac k) :
    (∃ a, SeriesValue φ x a) ∨ ∃ a, SeriesValue φ x⁻¹ a := by
  obtain ⟨f,g,hg,rfl⟩ := IsFractionRing.div_surjective (A:=MvPowerSeries (Fin 3) k) x
  rcases le_or_gt g.order f.order with hle|hlt
  · obtain ⟨a,ha,_⟩ := h.finite_ratio (nonZeroDivisors.ne_zero hg) hle
    exact Or.inl ⟨a,ha⟩
  have hf : f ≠ 0 := by
    rintro rfl
    rw [order_zero] at hlt
    exact not_top_lt hlt
  obtain ⟨a,ha,_⟩ := h.finite_ratio hf hlt.le
  exact Or.inr ⟨a,by rw [inv_div]; exact ha⟩

def localOrder (h : GeneralChart φ) : ValuationSubring (LocalFrac k) where
  carrier := {x | ∃ a, SeriesValue φ x a}
  zero_mem' := ⟨0,SeriesValue.zero _⟩
  one_mem' := ⟨1,SeriesValue.one _⟩
  add_mem' := by rintro x y ⟨a,ha⟩ ⟨b,hb⟩; exact ⟨a+b,ha.add hb⟩
  mul_mem' := by rintro x y ⟨a,ha⟩ ⟨b,hb⟩; exact ⟨a*b,ha.mul hb⟩
  neg_mem' := by rintro x ⟨a,ha⟩; exact ⟨-a,ha.neg⟩
  mem_or_inv_mem' := h.total

theorem order_iff (hg : g ≠ 0) :
    intoLocal k f / intoLocal k g ∈ h.localOrder ↔ g.order ≤ f.order := by
  refine ⟨?_,fun hle => (h.finite_ratio hg hle).imp fun _ h => h.1⟩
  rintro ⟨a,ha⟩
  by_contra! hlt
  have hf : f ≠ 0 := by
    rintro rfl
    rw [order_zero] at hlt
    exact not_top_lt hlt
  obtain ⟨b,hb,he⟩ := h.finite_ratio hf hlt.le
  have hz : b = 0 := not_ne_iff.mp (mt he.mp hlt.ne)
  have hc := ha.mul hb
  rw [← inv_div,inv_mul_cancel₀ (div_ne_zero (into_local_ne hg) (into_local_ne hf)),
    hz,mul_zero] at hc
  exact zero_ne_one (hc.unique (SeriesValue.one φ))

end GeneralChart

end Septic.QuarticMotion
