import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Записка 62. §6. Невырожденная оценка внешних форм на линейно независимой тройке. -/
namespace Septic.QuarticMotion
open Finset Module exteriorPower
open scoped Classical
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] {v : Fin 3 → V}

theorem three_coordinates (hv : LinearIndependent k v) :
    ∃ f : Fin 3 → Dual k V, ∀ i j, f j (v i) = if i = j then 1 else 0 := by
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective _
    (linearIndependent_iff_ker.mp hv)
  refine ⟨fun j => (Finsupp.lapply j).comp p,fun i j => ?_⟩
  have he := LinearMap.congr_fun hp (Finsupp.single i 1)
  rw [LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul,
    LinearMap.id_apply] at he
  change p (v i) j = _
  rw [he,Finsupp.single_apply]

noncomputable def tripleEvaluation (k : Type) [Field k] {W : Type}
    [AddCommGroup W] [Module k W] (v : Fin 3 → W) :
    Dual k (⋀[k]^3 (Dual k W)) :=
  (Module.Dual.eval k _ (ιMulti k 3 v)).comp (pairingDual k W 3)

theorem triple_hit (hv : LinearIndependent k v) :
    ∃ w, tripleEvaluation k v w = 1 := by
  obtain ⟨f,hf⟩ := three_coordinates hv
  refine ⟨ιMulti k 3 f,?_⟩
  change pairingDual k V 3 (ιMulti k 3 f) (ιMulti k 3 v) = 1
  rw [pairingDual_ιMulti_ιMulti]
  have he : Matrix.of (fun i j => f j (v i)) = (1 : Matrix (Fin 3) (Fin 3) k) := by
    ext i j
    rw [Matrix.of_apply,hf,Matrix.one_apply]
  rw [he,Matrix.det_one]

theorem some_triple_value (hv : LinearIndependent k v)
    {I : Type} (f : I → ⋀[k]^3 (Dual k V))
    (hf : Submodule.span k (Set.range f) = ⊤) :
    ∃ i, tripleEvaluation k v (f i) ≠ 0 := by
  by_contra! h
  have he : Submodule.span k (Set.range f) ≤ LinearMap.ker (tripleEvaluation k v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  rw [hf] at he
  obtain ⟨w,hw⟩ := triple_hit hv
  exact one_ne_zero (hw.symm.trans (LinearMap.mem_ker.mp (he (show w ∈ (⊤ : Submodule k _) from Submodule.mem_top))))

end Septic.QuarticMotion
