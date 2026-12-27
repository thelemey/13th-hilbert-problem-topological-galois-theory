import Septic.RootMotion
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Записка 44, §5. Автоморфизм подполя продолжается на любое
алгебраически замкнутое надполе. Дополнительный базис трансцендентности
можно оставить на месте. -/
namespace Septic
variable {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M]

theorem extend_ambient (e : F ≃+* F) :
    ∃ σ : M ≃+* M, ∀ a : F, σ (algebraMap F M a) = algebraMap F M (e a) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis F M
  let L := Algebra.adjoin F (Set.range ((↑) : s → M))
  letI : IsAlgClosure L M := ⟨inferInstance,hs.isAlgebraic⟩
  let b := hs.1.aevalEquiv
  let τ : L ≃+* L := b.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv s e).trans b.toRingEquiv)
  have he (a : F) : τ (algebraMap F L a) = algebraMap F L (e a) := by
    change b (MvPolynomial.map e (b.symm (algebraMap F L a))) = _
    rw [b.symm.commutes]
    change b (MvPolynomial.map e (MvPolynomial.C a)) = _
    rw [MvPolynomial.map_C]
    exact b.commutes _
  refine ⟨IsAlgClosure.equivOfEquiv M M τ,fun a => ?_⟩
  rw [IsScalarTower.algebraMap_apply F L M,IsAlgClosure.equivOfEquiv_algebraMap,he,
    ← IsScalarTower.algebraMap_apply F L M]

end Septic
