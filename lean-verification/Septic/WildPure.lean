import Septic.WildPureField
import Septic.WildTwistSystem
import Septic.WildAction

/-! Записка 56. §3. Конечный чисто несепарабельный шаг с единственным действием над исходным. -/
namespace Septic.Wild
open Finset Module Frobenius Polynomial IntermediateField Descent
open scoped Classical WithZero IntermediateField
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] [CharP L 17] [IsAlgClosed k]
    (H : CurveField k L)
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
variable [CharP K 17] [FiniteDimensional K L] [IsPurelyInseparable K L]
    (h : CurveField k K) (σ : A7 →* (K ≃ₐ[k] K)) (τ : A7 →* (L ≃ₐ[k] L))

include H

theorem pure_lift :
    ∃! ρ : A7 →* (L ≃ₐ[k] L), ∀ g a, ρ g (algebraMap K L a) = algebraMap K L (σ g a) := by
  obtain ⟨m,hm⟩ := IsPurelyInseparable.finrank_eq_pow K L 17
  obtain ⟨e,he⟩ := pure_equiv H hm
  let j (g : A7) := (e.trans ((σ g).toRingEquiv.trans e.symm)).toRingHom
  have hj (g x) : e (j g x) = σ g (e x) := e.apply_symm_apply _
  have hu (x) : j 1 x = x := e.injective (by rw [hj,map_one];rfl)
  have hmul (g r x) : j (g*r) x = j g (j r x) :=
    e.injective (by rw [hj,hj,hj,map_mul];rfl)
  have hf (a : K) : e (algebraMap K L a) = a^(17^m) :=
    (algebraMap K L).injective (by rw [he,map_pow])
  have ht (g a) : j g (algebraMap K L a) = algebraMap K L (σ g a) :=
    e.injective (by rw [hj,hf,hf,map_pow])
  have hc (g a) : j g (algebraMap k L a) = algebraMap k L a := by
    rw [IsScalarTower.algebraMap_apply k K L,ht,(σ g).commutes]
  obtain ⟨ρ,hρ⟩ := assemble k j hu hmul hc
  refine ⟨ρ,fun g a => (hρ _ _).trans (ht g a),?_⟩
  intro μ hμ
  apply MonoidHom.ext
  intro g
  apply AlgEquiv.ext
  intro x
  apply (iterateFrobenius L 17 m).injective
  rw [iterateFrobenius_def,iterateFrobenius_def,← map_pow,← map_pow,← he,hμ,hρ,ht]

include h in
theorem purely_inseparable (ht : ∀ g a, τ g (algebraMap K L a) = algebraMap K L (σ g a)) :
    invariantSpace h σ = ⊥ ↔ invariantSpace H τ = ⊥ := by
  obtain ⟨m,hm⟩ := IsPurelyInseparable.finrank_eq_pow K L 17
  obtain ⟨e,he⟩ := pure_equiv H hm
  letI := (algebraMap k K).charP (algebraMap k K).injective 17
  refine twist_invariants e (iterateFrobeniusEquiv k 17 m) ?_ h H σ τ ?_
  · intro a
    apply (algebraMap K L).injective
    rw [he,iterateFrobeniusEquiv_def,← IsScalarTower.algebraMap_apply,map_pow]
  intro g x
  apply (algebraMap K L).injective
  rw [he,← ht,he,map_pow]

end Septic.Wild
