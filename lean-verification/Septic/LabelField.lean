import Septic.RealizationGroup
import Mathlib.FieldTheory.Galois.Basic

/-! Записка 39, §1. Реализация поля разложения в фиксированном замыкании. -/
namespace Septic
open Polynomial IntermediateField

variable (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω]

abbrev labelField (x : Label → Ω) := adjoin K (Set.range x)

def labelIn (x : Label → Ω) (i : Label) : labelField K x :=
  ⟨x i,subset_adjoin K _ (Set.mem_range_self i)⟩

theorem labelIn_generate (x : Label → Ω) :
    adjoin K (Set.range (labelIn K x)) = ⊤ := by
  apply lift_injective (labelField K x)
  rw [lift_adjoin,lift_top,← Set.range_comp]
  rfl

variable {K} {a b c : K} {x : Label → Ω}
    (hx : RootLabels (algebraMap K Ω a) (algebraMap K Ω b) (algebraMap K Ω c) x)
include hx

theorem rootSet_septic : (septic a b c).rootSet Ω = Set.range x := by
  have hn : septic a b c ≠ 0 := by
    intro he
    have hd := degree_septic a b c
    simp [he] at hd
  ext z
  rw [mem_rootSet_of_ne hn]
  have hv : aeval z (septic a b c) =
      f (algebraMap K Ω a) (algebraMap K Ω b) (algebraMap K Ω c) z := by
    simp [septic,f]
  rw [hv]
  exact ⟨hx.all z,by rintro ⟨i,rfl⟩; exact hx.roots i⟩

theorem RootLabels.lift_K : RootLabels (algebraMap K (labelField K x) a)
    (algebraMap K (labelField K x) b) (algebraMap K (labelField K x) c) (labelIn K x) := by
  let v := (labelField K x).val
  have hm (z : labelField K x) :
      v (f (algebraMap K (labelField K x) a) (algebraMap K (labelField K x) b)
        (algebraMap K (labelField K x) c) z) =
      f (algebraMap K Ω a) (algebraMap K Ω b) (algebraMap K Ω c) (v z) := by
    simp [f]
  refine ⟨fun _ _ h => hx.inj (congrArg v h),fun i => v.injective ?_,?_⟩
  · exact (hm _).trans ((hx.roots i).trans (map_zero v).symm)
  · intro z hz
    obtain ⟨i,hi⟩ := hx.all (v z) (by rw [← hm,hz,map_zero])
    exact ⟨i,v.injective hi⟩

variable [IsAlgClosed Ω]

theorem label_splitting : IsSplittingField K (labelField K x) (septic a b c) := by
  unfold labelField
  rw [← rootSet_septic hx]
  exact adjoin_rootSet_isSplittingField (IsAlgClosed.splits_codomain _)

theorem label_galois [CharZero K] :
    FiniteDimensional K (labelField K x) ∧ IsGalois K (labelField K x) := by
  letI := label_splitting hx
  letI := IsSplittingField.finiteDimensional (labelField K x) (septic a b c)
  letI : Normal K (labelField K x) := Normal.of_isSplittingField (septic a b c)
  exact ⟨inferInstance,⟨⟩⟩

theorem restrict_realizes (hr : Realizes K x) : Realizes K (labelIn K x) := by
  letI := label_splitting hx
  letI : Normal K (labelField K x) := Normal.of_isSplittingField (septic a b c)
  intro g
  obtain ⟨σ,hσ⟩ := hr g
  refine ⟨σ.restrictNormal (labelField K x),fun i => Subtype.ext ?_⟩
  exact (σ.restrictNormal_commutes (labelField K x) (labelIn K x i)).trans (hσ i)

end Septic
