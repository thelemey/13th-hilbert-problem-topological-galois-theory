import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi

/-! Записка 04. §7, лемма 4. Двойственные координаты для независимых касательных направлений. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k J H : Type} [Field k] [Fintype J] [DecidableEq H] {t : H → J → k}

theorem jet_dual (ht : LinearIndependent k t) (i : H) :
    ∃ d : J → k, ∀ l, ∑ j, t l j * d j = if l = i then 1 else 0 := by
  let U := Submodule.span k (t '' {i}ᶜ)
  obtain ⟨f,hf,hi⟩ := LinearMap.exists_extend_of_notMem (0 : U →ₗ[k] k) (ht.notMem_span i) 1
  let e (j : J) : J → k := Pi.single j 1
  have he (z : J → k) : ∑ j, z j • e j = z := by
    funext l
    simp [e,Finset.sum_apply,Pi.single_apply]
  refine ⟨fun j => f (e j),fun l => ?_⟩
  have hv := congrArg f (he (t l))
  rw [map_sum] at hv
  simp only [map_smul,smul_eq_mul] at hv
  rw [hv]
  by_cases h : l = i
  · rw [if_pos h,h,hi]
  rw [if_neg h]
  have hl : t l ∈ U := Submodule.subset_span ⟨l,h,rfl⟩
  exact DFunLike.congr_fun hf (⟨t l,hl⟩ : U)

end Septic.CurveIndex
