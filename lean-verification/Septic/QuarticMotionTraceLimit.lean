import Septic.QuarticMotionBoundedAlgebra

/-! Записка 62. §9. Предельные значения как функции на произведении проколотых дисков. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}

noncomputable def slide (z : punctured) (i : Fin 3) (w : ℂ) : punctured :=
  if h : update z.val i w ∈ punctured then ⟨_,h⟩ else z

theorem slide_val (hw : w ∈ hole) :
    (slide z i w).val = update z.val i w := by
  have hh : update z.val i w ∈ punctured := by
    have e : update z.val i w ∈ polyDomain ∅ :=
      poly_update (poly_point z) (by simpa [axisDomain] using hw)
    rwa [poly_empty] at e
  simp [slide,hh]

def IsTrace (i : Fin 3) (F G : boundedAlgebra) : Prop :=
  ∀ z, Tendsto (fun w => atPoint (slide z i w) F) (𝓝[≠] 0) (𝓝 (atPoint z G))

theorem trace_exists (i : Fin 3) (F : boundedAlgebra) :
    ∃ G, IsTrace i F G ∧ ∃ D : boundedAlgebra, F = G + axisX i * D := by
  obtain ⟨f,B,hf,ef⟩ := (show HasRepresentative F.val from F.property)
  let G : boundedAlgebra := ⟨fun z => axisValue i f z.val,
    axisValue i f,B,(hf.value i).mono (empty_subset _),fun _ => rfl⟩
  let D : boundedAlgebra := ⟨fun z => divideAxis i f z.val,
    divideAxis i f,_,hf.divide i,fun _ => rfl⟩
  refine ⟨G,fun z => ?_,D,?_⟩
  · have hh := hf.slice (poly_mono (subset_insert i ∅) (poly_point z))
    have ht := (hh.fills.differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
    apply (ht.continuousWithinAt (s:={0}ᶜ)).tendsto.congr'
    filter_upwards [near_hole] with w hw
    rw [fill_agrees hw]
    change f (update z.val i w) = F.val (slide z i w)
    rw [← ef,slide_val hw]
  apply bounded_ext
  intro z
  change F.val z = axisValue i f z.val + z.val i * ((f z.val - axisValue i f z.val) / z.val i)
  rw [← ef,mul_div_cancel₀ _ (z.property i).1,add_sub_cancel]

end Septic.QuarticMotion
