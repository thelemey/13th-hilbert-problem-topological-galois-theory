import Septic.NinetyRecoverRestrictions
import Mathlib.Algebra.Module.Submodule.Union

/-! Записка 52. §8. Одна непостоянная функция определяет вложение всей базы сжатия. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {k P Ω : Type} [Field k] [Field P] [Field Ω] [Algebra k P] [Algebra k Ω]
    [Algebra P Ω] [IsScalarTower k P Ω] {K : IntermediateField k Ω}

def Separates (K : IntermediateField k Ω) (q : P) : Prop :=
  ∀ η : Ω ≃ₐ[K] Ω, η (algebraMap P Ω q) = algebraMap P Ω q →
    ∀ x : P, η (algebraMap P Ω x) = algebraMap P Ω x

theorem separator [IsAlgClosed k] [Infinite k] [Algebra.IsAlgebraic K Ω]
    (hf : (⊤ : IntermediateField k P).FG) {v : P} (hv : Transcendental k v) :
    ∃ q : P, Transcendental k q ∧ Separates K q := by
  let i := IsScalarTower.toAlgHom k P Ω
  let S := Set.range (conjugateMap K P) \ {i}
  have hs : S.Finite := (finite_restrictions (K:=K) hf).diff
  letI : Finite S := hs.to_subtype
  let U (s : S) := LinearMap.ker (s.val.toLinearMap - i.toLinearMap)
  have he (s : S) (x : P) : x ∈ U s ↔ s.val x = i x :=
    LinearMap.mem_ker.trans sub_eq_zero
  have hn (s : S) : U s ≠ ⊤ := by
    intro hh
    apply s.property.2
    exact Set.mem_singleton_iff.mpr (AlgHom.ext (fun x => (he s x).mp (by rw [hh]; trivial)))
  obtain ⟨q,hq⟩ := Submodule.exists_forall_notMem_of_forall_ne_top U hn
  have hq' : Separates K q := by
    intro η hη x
    by_cases h : conjugateMap K P η = i
    · exact DFunLike.congr_fun h x
    let s : S := ⟨_,Set.mem_range_self η,h⟩
    exact (hq s ((he s q).mpr hη)).elim
  by_cases ht : IsAlgebraic k q
  · have hh : q ∈ algebraicClosure k P := mem_algebraicClosure_iff.mpr ht
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k P)] at hh
    obtain ⟨a,rfl⟩ := mem_bot.mp hh
    refine ⟨v,hv,fun η _ => hq' η ?_⟩
    rw [← IsScalarTower.algebraMap_apply k P Ω]
    exact (η.restrictScalars k).commutes _
  exact ⟨q,ht,hq'⟩

end Septic.Ninety
