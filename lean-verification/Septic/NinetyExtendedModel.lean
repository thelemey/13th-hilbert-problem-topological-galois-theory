import Septic.NinetyProduct
import Septic.NinetyCurve

/-! Записка 52. Переход к модели над расширенными константами на независимом произведении. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical TensorProduct IntermediateField
variable {k M K N : Type} [Field k] [Field M] [Field K] [Field N]
    [Algebra k M] [Algebra k K] [Algebra K N] [Algebra k N] [IsScalarTower k K N]
    {j : M →ₐ[k] N} {s : M}

variable {l : k} {z : Label → M}

theorem extend_model [IsAlgClosed K] (m : Model l s z)
    (hi : Function.Injective (tensorEval K j)) (gen : adjoin K (Set.range j) = ⊤) :
    Model (algebraMap k K l) (j s) (j ∘ z) := by
  have hp := congrArg (algebraMap k K) m.parameter
  have hu : Function.Injective (j ∘ z) := j.injective.comp m.inj
  refine ⟨?_,parameter_independent hi m.trans,hu,factor hu ?_,?_⟩
  · simpa only [map_sub,map_mul,map_pow,map_ofNat,map_zero] using hp
  · intro i
    have hh := congrArg j (root m.eqn i)
    change j.toRingHom (f (algebraMap k M l) (z i)) = j s at hh
    rw [map_f] at hh
    rw [Function.comp_apply,← IsScalarTower.algebraMap_apply k K N,← j.commutes]
    exact hh
  let T := adjoin K (Set.range (j ∘ z))
  have hl : adjoin k (Set.range z) ≤ (T.restrictScalars k).comap j := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact subset_adjoin K _ (Set.mem_range_self (f:=j ∘ z) i)
  rw [m.gen] at hl
  apply top_le_iff.mp
  rw [← gen]
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨x,rfl⟩
  exact hl (show x ∈ (⊤ : IntermediateField k M) from trivial)

end Septic.Ninety
