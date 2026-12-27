import Septic.FormsExt
import Septic.DerivativeDifference
import Septic.CrossRank

/-! Записка 48. Ранг линейного отображения на дифференцированиях
вычисляется по полю, на котором обнуляются элементы его ядра. -/
namespace Septic
open Module IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {v z : Label → M}
variable {n : ℕ}

noncomputable def sampleDerivations (k : Type) [Field k] [Algebra k M] (u : Fin n → M) :
    Derivation k M M →ₗ[M] (Fin n → M) where
  toFun d := fun i => d (u i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sample_surjective [CharZero M] {u : Fin n → M} (h : AlgebraicIndependent k u) :
    Function.Surjective (sampleDerivations k u) := by
  classical
  obtain ⟨d,hd⟩ := coordinates_of_independent h
  intro b
  refine ⟨∑ i, b i • d i,?_⟩
  rw [map_sum]
  funext i
  simp [Finset.sum_apply,sampleDerivations,hd]

theorem restriction_rank [CharZero M] {V : Type} [AddCommGroup V] [Module M V]
    (D : IntermediateField k M) (hn : Algebra.trdeg k D = n)
    (f : Derivation k M M →ₗ[M] V)
    (hf : ∀ d, f d = 0 ↔ ∀ u ∈ D, d u = 0) : finrank M (LinearMap.range f) = n := by
  obtain ⟨b,hb⟩ := finite_coordinates hn
  let g := sampleDerivations k (D.val ∘ b)
  have he : LinearMap.ker f = LinearMap.ker g := by
    ext d
    rw [LinearMap.mem_ker,LinearMap.mem_ker,hf]
    constructor
    · exact fun h => funext (fun i => h _ (b i).property)
    · intro h x hx
      have hh (i) : d (algebraMap D M (b i)) - algebraMap D M ((0 : Derivation k D D) (b i))
          ∈ (⊥ : Submodule D M) := by
        change d (D.val (b i)) - D.val 0 ∈ (⊥ : Submodule D M)
        rw [map_zero,sub_zero,Submodule.mem_bot]
        exact congrFun h i
      have hu := derivative_difference hb 0 d ⊥ hh (⟨x,hx⟩ : D)
      change d x - D.val 0 ∈ (⊥ : Submodule D M) at hu
      rwa [map_zero,sub_zero,Submodule.mem_bot] at hu
  have hs : Function.Surjective g := sample_surjective (hb.1.map' D.val.injective)
  rw [← f.quotKerEquivRange.finrank_eq,he,g.quotKerEquivRange.finrank_eq,
    LinearMap.range_eq_top.mpr hs,finrank_top,finrank_pi,Fintype.card_fin]

end Septic
