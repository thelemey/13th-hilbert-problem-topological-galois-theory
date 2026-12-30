import Septic.PriceSecantEquation
import Septic.TensorPair

/-! Записка 58. §8. Любое отличное вложение поля общего сечения даёт вторую точку секущей. -/
namespace Septic.Price
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k U M Ω I : Type} [Field k] [Field U] [Field M] [Field Ω] [Algebra k U]
    [Algebra k M] [Algebra U M] [IsScalarTower k U M] [Algebra k Ω] [Algebra M Ω]
    [Algebra U Ω] [IsScalarTower k M Ω] [IsScalarTower U M Ω] [IsScalarTower k U Ω]
    [Fintype I] {t : I → M} {f : I → U} {q : I} {P : IntermediateField k M}

noncomputable def incidenceValue (t : I → M) (f : I → U) :=
  ∑ i, t i * algebraMap U M (f i)

noncomputable def onCurve (U : Type) [Field U] [Algebra k U] [Algebra U M]
    [IsScalarTower k U M] (φ : M →ₐ[P] Ω) : U →ₐ[k] Ω :=
  (φ.restrictScalars k).comp (IsScalarTower.toAlgHom k U M)

omit [Fintype I] [Algebra k Ω] [IsScalarTower k M Ω] in
theorem fixes_base (φ : M →ₐ[P] Ω) (z : M) (hz : z ∈ P) :
    φ z = algebraMap M Ω z := φ.commutes ⟨z,hz⟩

omit [IsScalarTower k U Ω] in
theorem secant_embedding (ht : ∀ i, t i ∈ P) (hs : incidenceValue t f ∈ P)
    (φ : M →ₐ[P] Ω) : Secant (algebraMap M Ω ∘ t) f (onCurve U φ) := by
  have he := fixes_base φ _ hs
  unfold incidenceValue at he
  rw [map_sum,map_sum] at he
  unfold Secant
  simp only [mul_sub,sum_sub_distrib,sub_eq_zero,Function.comp_apply]
  refine Eq.trans ?_ (he.trans ?_)
  · exact sum_congr rfl fun i _ => by rw [map_mul,fixes_base φ _ (ht i)];rfl
  exact sum_congr rfl fun i _ => by rw [map_mul,← IsScalarTower.algebraMap_apply U M Ω]

omit [Fintype I] in
theorem secant_distinct (ht : ∀ i, t i ∈ P) (hm : adjoin U (Set.range t) = ⊤)
    (hg : adjoin k (Set.range f) = ⊤) {φ : M →ₐ[P] Ω}
    (hn : φ ≠ IsScalarTower.toAlgHom P M Ω) :
    ∃ i, onCurve U φ (f i) ≠ algebraMap U Ω (f i) := by
  by_contra! hh
  have he (a : U) : φ (algebraMap U M a) = algebraMap M Ω (algebraMap U M a) := by
    rw [← IsScalarTower.algebraMap_apply U M Ω]
    let j := IsScalarTower.toAlgHom k U Ω
    exact tensor_eq_on_adjoin (F:=k) (onCurve U φ).toRingHom j.toRingHom
      (fun c => ((onCurve U φ).commutes c).trans (j.commutes c).symm)
      (s:=Set.range f) (by rintro _ ⟨i,rfl⟩;exact hh i) ⟨a,by rw [hg];trivial⟩
  apply hn
  exact AlgHom.ext fun z => tensor_eq_on_adjoin (F:=U) φ.toRingHom (algebraMap M Ω)
    he (s:=Set.range t) (by rintro _ ⟨i,rfl⟩;exact fixes_base φ _ (ht i)) ⟨z,by rw [hm];trivial⟩

end Septic.Price
