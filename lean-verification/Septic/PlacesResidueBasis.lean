import Septic.PlacesFamily
import Septic.PlacesExtend
import Septic.HasseGaussTranscendental
import Septic.AlgebraicTransport
import Septic.TwoParameters

/-! Записка 59. §3. Подъём базиса трансцендентности вычетов в одно поле аргументов. -/
namespace Septic.Places
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra K Ω]
open HasseWitt IsLocalRing
variable {V : ValuationSubring Ω} {W : ValuationSubring K} {j : Resid W →+* Resid V}

def Low (k : Type) [Field k] [Algebra k K] (W : ValuationSubring K) : Prop :=
  Algebra.trdeg (residueOf k W) (Resid W) < 3

theorem lifts_basis (hj : ExtendsPlace W V j) (ht : Low k W) :
    ∃ D : Argument k K, ∀ b : Resid W,
      IsAlgebraic (residueOf (algebraicClosure D.val Ω) V) (j b) := by
  let c := residueOf k W
  obtain ⟨s,hb⟩ := exists_isTranscendenceBasis c (Resid W)
  choose x hx using fun i : s => residue_surjective (R:=W) i.val
  let a (i : s) : K := (x i).val
  let D := adjoin k (Set.range a)
  have hd : Algebra.trdeg k D < 3 := by
    apply (trdeg_generators k a).trans_lt
    rw [hb.cardinalMk_eq_trdeg]
    exact ht
  let T := algebraicClosure D Ω
  let B := residueOf T V
  have lift (z : K) (hz : z ∈ D) {u : Resid W} (hu : Reduces W z u) :
      IsAlgebraic B (j u) := by
    let t := algebraMap D T (⟨z,hz⟩ : D)
    have hm : j u ∈ B := ⟨t,hj.map hu⟩
    exact isAlgebraic_algebraMap (A:=Resid V) (⟨_,hm⟩ : B)
  refine ⟨⟨D,hd⟩,fun b => ?_⟩
  letI := hb.isAlgebraic
  have he : IsAlgebraic (adjoin c (Set.range (Subtype.val : s → Resid W))) b :=
    IsAlgebraic.tower_top_of_subalgebra_le (algebra_adjoin_le_adjoin c _)
      (Algebra.IsAlgebraic.isAlgebraic b)
  refine transport_adjoin j ?_ ?_ he
  · intro y
    obtain ⟨z,hz⟩ := residueOf.lifts k W y
    exact lift _ (D.algebraMap_mem z) hz
  rintro _ ⟨i,rfl⟩
  exact lift _ (subset_adjoin k _ (Set.mem_range_self i)) ⟨x i,rfl,hx i⟩

end Septic.Places
