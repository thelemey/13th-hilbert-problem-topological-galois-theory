import Septic.PlacesResidueDrop
import Septic.HasseValuationFactor
import Mathlib.RingTheory.Jacobson.Ring

/-! Записка 59. §5. Нетривиальное нормирование без полюсов на произвольном конечном списке. -/
namespace Septic.Places
open HasseWitt IsLocalRing Cardinal
open scoped Classical
variable {k K : Type} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K}

theorem not_field {A : Subalgebra k K} [Algebra.FiniteType k A]
    {t : K} (ht : Transcendental k t) (ha : t ∈ A) : ¬ IsField A := by
  intro h
  letI : Field A := h.toField
  letI : Module.Finite k A := finite_of_finite_type_of_isJacobsonRing k A
  exact ht ((Algebra.IsAlgebraic.isAlgebraic (R:=k) (⟨t,ha⟩ : A)).algHom A.val)

theorem avoid_poles {t : K} (ht : Transcendental k t) {s : Set K} (hs : s.Finite) :
    ∃ V : ValuationSubring K, Over k V ∧ V ≠ ⊤ ∧ s ⊆ V := by
  let A := Algebra.adjoin k (insert t s)
  letI : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite (hs.insert t)
  have hn : ¬ IsField A := not_field ht (Algebra.subset_adjoin (Set.mem_insert _ _))
  obtain ⟨I,hI⟩ := Ideal.exists_maximal A
  obtain ⟨⟨a,ha⟩,hne⟩ := Submodule.nonzero_mem_of_bot_lt (Ideal.bot_lt_of_maximal I hn)
  obtain ⟨V,j,_,hj⟩ := factor_place A.val.toRingHom (show Function.Injective A.val from Subtype.val_injective)
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have he (z : K) (hz : z ∈ A) : z ∈ V := by
    obtain ⟨x,hx,_⟩ := hj ⟨z,hz⟩
    change x.val = z at hx
    exact hx ▸ x.property
  refine ⟨V,fun c => he _ (A.algebraMap_mem c),?_,
    fun _ h => he _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ h))⟩
  have hv := hj a
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero] at hv
  rcases zero_iff.mp hv with h|h
  · exact (hne (Subtype.ext (show a = 0 from Subtype.ext h))).elim
  exact fun e => h (by rw [e];trivial)

end Septic.Places
