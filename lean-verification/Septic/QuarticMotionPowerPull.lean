import Septic.QuarticMotionDiskPower
import Septic.QuarticMotionBoundedAlgebra

/-! Записка 62. §9. Обратный образ ограниченной функции при степенной замене. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}

theorem power_update (m : ℕ) (z : Fin 3 → ℂ) (i : Fin 3) (w : ℂ) :
    (fun j => (update z i w j)^m) = update (fun j => z j ^ m) i (w^m) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  rw [update_of_ne hj,update_of_ne hj]

theorem power_hole {m : ℕ} (hm : 0 < m) (hw : w ∈ hole) : w^m ∈ hole := by
  rw [mem_hole,norm_pow]
  exact ⟨pow_lt_one₀ (norm_nonneg _) (mem_hole.mp hw).1 hm.ne',
    pow_ne_zero m (mem_hole.mp hw).2⟩

noncomputable def powerPull {m : ℕ} (hm : 0 < m) :
    boundedAlgebra →ₐ[ℂ] boundedAlgebra where
  toFun F := by
    refine ⟨fun z => F.val (diskPower hm z),?_⟩
    obtain ⟨f,B,hf,ef⟩ := (show HasRepresentative F.val from F.property)
    refine ⟨fun z => f (fun i => (z i)^m),
      B,⟨?_,?_⟩,fun z => ef (diskPower hm z)⟩
    · intro z hz i
      have hh : (fun i => (z i)^m) ∈ polyDomain ∅ := by
        rw [poly_empty] at hz
        exact poly_point (diskPower hm ⟨z,hz⟩)
      simp only [power_update]
      apply (hf.regular _ hh i).comp (differentiableOn_id.pow m)
      intro w hw
      simp only [axisDomain,notMem_empty,if_false] at hw ⊢
      exact power_hole hm hw
    intro z hz
    rw [poly_empty] at hz
    exact hf.bounded _ (poly_point (diskPower hm ⟨z,hz⟩))
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem point_power {m : ℕ} (hm : 0 < m) (z : punctured) (F : boundedAlgebra) :
    atPoint z (powerPull hm F) = atPoint (diskPower hm z) F := rfl

theorem pull_coordinate {m : ℕ} (hm : 0 < m) (i : Fin 3) :
    powerPull hm (axisX i) = (axisX i)^m := by
  apply bounded_ext
  intro z
  change atPoint z (powerPull hm (axisX i)) = atPoint z ((axisX i)^m)
  rw [map_pow,point_power]
  rfl

end Septic.QuarticMotion
