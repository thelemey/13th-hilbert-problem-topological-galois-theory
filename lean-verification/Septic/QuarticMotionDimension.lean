import Septic.SepticGroup
import Septic.Stage
import Septic.AlgebraicTransport
import Septic.TwoParameters

/-! Записка 62. §1. Степень трансцендентности композита из гипотез записки. -/
namespace Septic.QuarticMotion
open Polynomial
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open IntermediateField
variable {K E : IntermediateField k M} {L : IntermediateField K M} {a b z u v : M}

theorem algebraic_labels (hx : RootLabels a b z x) (l : Label) :
    IsAlgebraic (coeffField k a b z) (x l) := by
  obtain ⟨a',b',z',hx'⟩ := over_coeff hx (le_refl (coeffField k a b z))
  refine ⟨septic a' b' z',(monic_septic ..).ne_zero,?_⟩
  simpa [septic,Septic.f] using hx'.roots l

theorem orientation_algebraic (hx : RootLabels a b z x) (k : Type) [Field k] [Algebra k M] :
    orientedBase k a b z x ≤ (algebraicClosure (coeffField k a b z) M).restrictScalars k := by
  let B := coeffField k a b z
  let T := algebraicClosure B M
  let t (i : Label) : T := ⟨x i,mem_algebraicClosure_iff.mpr (algebraic_labels hx i)⟩
  have hd : delta x ∈ T := by
    have hh : T.val (delta t) = delta x := map_delta T.val.toRingHom t
    rw [← hh]
    exact (delta t).property
  apply adjoin_le_iff.mpr
  apply Set.insert_subset hd
  exact fun _ h => T.algebraMap_mem (⟨_,subset_adjoin k _ h⟩ : B)

theorem composite_dimension (hi : AlgebraicIndependent k ![a,b,z]) (hx : RootLabels a b z x)
    (hE : ∀ t ∈ E, IsAlgebraic (orientedBase k a b z x) t)
    (hm : E ⊔ (septicField k a b z x).restrictScalars k = ⊤) :
    Algebra.trdeg k M = 3 := by
  let B := coeffField k a b z
  let K := orientedBase k a b z x
  let L := septicField k a b z x
  have hK (t : K) : IsAlgebraic B (algebraMap K M t) :=
    mem_algebraicClosure_iff.mp (orientation_algebraic hx k t.property)
  have he (t : E) : IsAlgebraic B (algebraMap E M t) :=
    transport_algebraic (RingHom.id M) hK (hE _ t.property)
  have hl (t : M) (h : t ∈ (L : Set M)) : IsAlgebraic B t :=
    algebraic_adjoin_of hK (by rintro _ ⟨i,rfl⟩;exact algebraic_labels hx i)
      (algebraic_mem_of (show t ∈ L from h))
  haveI : Algebra.IsAlgebraic B M := by
    refine ⟨fun t => algebraic_adjoin_of he hl (algebraic_mem_of ?_)⟩
    change t ∈ (stageField L E).restrictScalars k
    rw [stageField_eq,show E ⊔ L.restrictScalars k = ⊤ from hm]
    exact mem_top
  have ht := trdeg_add_eq k B (A:=M)
  rw [trdeg_eq_zero (R:=B),add_zero] at ht
  apply le_antisymm
  · rw [← ht]
    simpa [Cardinal.mk_fin] using trdeg_generators k ![a,b,z]
  simpa [Cardinal.mk_fin] using hi.cardinalMk_le_trdeg

end Septic.QuarticMotion
