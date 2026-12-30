import Septic.PricePNTDetect
import Septic.PricePNTDecay
import Septic.PricePNTPersistence

/-! Записка 58. §3. Тауберова теорема для ограниченной нормированной ошибки. -/
namespace Septic.Price
open MeasureTheory Filter
open scoped Topology
namespace Counting
noncomputable section
open Set
variable {f : ℝ → ℝ} {C a B : ℝ} {F : ℂ → ℂ}

theorem tauberian (hf : Measurable f) (hb : ∀ t, |f t| ≤ C) (hm : Slow f)
    (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re})
    (he : ∀ {s : ℂ}, 0 < s.re → lap f s = F s) :
    Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hu,hv⟩ := choose_width hε
  have hh := no_persistent_error hf hb (fun _ hB => average_decay hf hb hF he hB)
    hδ (half_pos hε)
  obtain ⟨y,hy⟩ := eventually_atTop.1 hh
  filter_upwards [eventually_ge_atTop (y+δ)] with x hx
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor
  · by_contra! h
    exact hy (x-δ) (by linarith) (-1) (by simp) (hm.below h hv)
  by_contra! h
  exact hy (x+δ) (by linarith) 1 abs_one (hm.above h hu)

end

end Counting

end Septic.Price
