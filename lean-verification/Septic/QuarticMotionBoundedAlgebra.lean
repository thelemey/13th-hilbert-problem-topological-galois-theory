import Septic.QuarticMotionDivideAxis
import Septic.QuarticMotionFilledPolydisc

/-! Записка 62. §9. Алгебра ограниченных раздельно голоморфных функций на произведении проколотых дисков. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}

def HasRepresentative (F : punctured → ℂ) : Prop :=
  ∃ (f : (Fin 3 → ℂ) → ℂ) (B : ℝ), PolyBound f B ∅ ∧ ∀ z : punctured, f z.val = F z

theorem has_constant (c : ℂ) : HasRepresentative (fun _ => c) :=
  ⟨fun _ => c,‖c‖,⟨fun _ _ _ => differentiableOn_const _,fun _ _ => le_rfl⟩,
    fun _ => rfl⟩

noncomputable def boundedAlgebra : Subalgebra ℂ (punctured → ℂ) where
  carrier := {F | HasRepresentative F}
  zero_mem' := has_constant 0
  one_mem' := has_constant 1
  algebraMap_mem' := has_constant
  add_mem' := by
    rintro F G ⟨f,B,hf,ef⟩ ⟨g,D,hg,eg⟩
    refine ⟨fun z => f z + g z,B+D,⟨fun z hz i =>
      (hf.regular z hz i).add (hg.regular z hz i),?_⟩,fun z => ?_⟩
    · exact fun z hz => (norm_add_le _ _).trans
        (add_le_add (hf.bounded z hz) (hg.bounded z hz))
    simp only [ef,eg,Pi.add_apply]
  mul_mem' := by
    rintro F G ⟨f,B,hf,ef⟩ ⟨g,D,hg,eg⟩
    refine ⟨fun z => f z * g z,B*D,⟨fun z hz i =>
      (hf.regular z hz i).mul (hg.regular z hz i),?_⟩,fun z => ?_⟩
    · intro z hz
      rw [norm_mul]
      exact mul_le_mul (hf.bounded z hz) (hg.bounded z hz) (norm_nonneg _)
        ((norm_nonneg _).trans (hf.bounded z hz))
    simp only [ef,eg,Pi.mul_apply]

theorem poly_point (z : punctured) : z.val ∈ polyDomain ∅ := by
  rw [poly_empty]
  exact z.property

noncomputable def axisX (i : Fin 3) : boundedAlgebra := by
  refine ⟨fun z => z.val i,fun z => z i,1,⟨?_,?_⟩,fun _ => rfl⟩
  · intro z hz j
    by_cases hj : i = j
    · subst j
      simpa only [update_self] using (differentiableOn_id (𝕜:=ℂ) (s:=axisDomain ∅ i))
    simp only [update_of_ne hj]
    exact differentiableOn_const _
  intro z hz
  rw [poly_empty] at hz
  exact (hz i).2.le

@[ext] theorem bounded_ext {F G : boundedAlgebra}
    (h : ∀ z : punctured, F.val z = G.val z) : F = G :=
  Subtype.ext (funext h)

noncomputable def atPoint (z : punctured) : boundedAlgebra →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : punctured => ℂ) z).comp boundedAlgebra.val

end Septic.QuarticMotion
