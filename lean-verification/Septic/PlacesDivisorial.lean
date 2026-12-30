import Septic.PlacesCyclicRestriction
import Septic.PlacesResidueDimension

/-! Записка 59. §5. Дивизориальность ограничения по размерности малого поля и двум параметрам. -/
namespace Septic.Places
open HasseWitt IsLocalRing Cardinal
open scoped Classical
variable {F k K M Ω : Type} [Field F] [Field k] [Field K] [Field M] [Field Ω]
    [Algebra F k] [Algebra F M] [Algebra k K] [Algebra K Ω] [Algebra k Ω]
    [IsScalarTower k K Ω] [Algebra M Ω] [Algebra F Ω]
    [IsScalarTower F M Ω] [IsScalarTower F k Ω] {V : ValuationSubring Ω}

structure Divisorial (k : Type) [Field k] [Algebra k K] (W : ValuationSubring K) : Prop where
  over : Over k W
  discrete : ∃ t : K, t ≠ 0 ∧ Reduces W t 0 ∧ CyclicOn W t Set.univ
  dimension : Algebra.trdeg (residueOf k W) (Resid W) = 2

theorem dimension_two {r : Cardinal} (h : r < 3) (hl : 4 ≤ 2 + r) : r = 2 := by
  have hh (n : ℕ) : r ≤ (n : Cardinal) ↔ r < (n : Cardinal) + 1 := by
    rw [← Order.lt_succ_iff,Cardinal.succ_natCast]
  apply le_antisymm
  · apply (hh 2).mpr
    norm_num
    exact h
  by_contra! h'
  have he : r ≤ (1 : ℕ) := (hh 1).mpr (by norm_num;exact h')
  have hf := hl.trans (add_le_add le_rfl he)
  norm_num at hf

theorem divisorial [Algebra.IsAlgebraic K Ω] (hd : Algebra.trdeg k K = 3)
    (hf : Algebra.trdeg F k = 2) (hm : 4 ≤ Algebra.trdeg F M)
    (j : M →+* Resid V) (hj : ∀ a, Reduces V (algebraMap M Ω a) (j a))
    (hk : Torus.ConstantUnits k V) {t : K} (hn : algebraMap K Ω t ≠ 0)
    (hz : Reduces V (algebraMap K Ω t) 0) (hc : CyclicOn V (algebraMap K Ω t) Set.univ) :
    Divisorial k (restrictPlace K V) := by
  have ho : Over k (restrictPlace K V) := by
    intro a
    change algebraMap K Ω (algebraMap k K a) ∈ V
    rw [← IsScalarTower.algebraMap_apply]
    by_cases h : a = 0
    · rw [h,map_zero]; exact V.zero_mem
    exact V.mem_of_valuation_le_one _ (hk a h).le
  have ht := (map_ne_zero _).mp hn
  have hr := restrict_zero hz
  have hne : restrictPlace K V ≠ ⊤ := by
    intro he
    exact ((zero_iff.mp hr).resolve_left ht) (by rw [he];trivial)
  refine ⟨ho,⟨t,ht,hr,restrict_cyclic ht hc⟩,dimension_two
    (low_of_nontrivial ho hne hd.le) ?_⟩
  have hl := hm.trans (residue_dimension ho j hj)
  rwa [hf] at hl

end Septic.Places
