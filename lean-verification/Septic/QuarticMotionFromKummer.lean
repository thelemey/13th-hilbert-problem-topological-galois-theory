import Septic.QuarticMotionPowerFraction

/-! Записка 62. §9. От расщепления после степенной замены к рациональному полю вычетов. -/
namespace Septic.QuarticMotion
open MvPowerSeries IntermediateField
open scoped Classical ENat
variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L] [Algebra L M]
    {V : ValuationSubring M} {m : ℕ} {ι : L →+* LocalFrac k}

theorem from_kummer (hm : 0 < m)
    (hc : ∀ c : k, ι (algebraMap k L c) = intoLocal k (C c))
    (hv : ∀ a : L, algebraMap L M a ∈ V ↔ ι a ∈ diskPlace k)
    (hs : ∀ x : M, (minpoly L x).Splits ((ramified k hm).comp ι)) :
    RationalSplitting k L V := by
  letI : Algebra L (LocalFrac k) := ((ramified k hm).comp ι).toAlgebra
  refine ⟨LocalFrac k,inferInstance,inferInstance,diskPlace k,diskConstants k,?_,hs,?_,?_⟩
  · intro a
    change algebraMap L M a ∈ V ↔ ramified k hm (ι a) ∈ diskPlace k
    rw [ramified_place,hv]
  · intro c
    change Reduces (diskPlace k) (ramified k hm (ι (algebraMap k L c))) (diskConstants k c)
    rw [hc,ramified_constant]
    exact disk_constant c
  letI : Algebra k (Resid (diskPlace k)) := (diskConstants k).toAlgebra
  exact ⟨{ (diskResidue k).toRingHom with
    commutes' := fun c => (diskResidue k).apply_symm_apply (algebraMap k (RationalPlane k) c) }⟩

end Septic.QuarticMotion
