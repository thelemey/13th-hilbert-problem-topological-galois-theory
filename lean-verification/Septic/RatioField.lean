import Septic.RatioAction

/-! Записка 43, §6. Поле отношений в общем алгебраическом
замыкании, с выделенными координатами под действием группы. -/
namespace Septic
open IntermediateField Module

variable {E M Ω : Type} [Field E] [Field M] [Field Ω] [Algebra M Ω]
    {a : Label → M} {x : Label → Ω}

noncomputable abbrev ratioField (M : Type) [Field M] [Algebra M Ω] (x : Label → Ω) :=
  adjoin M (Set.range (sixRatios x))

theorem root_ratio_mem (M : Type) [Field M] [Algebra M Ω] (x : Label → Ω) (i : Label) :
    x i / x 0 ∈ ratioField M x := by
  refine Fin.cases ?_ (fun j => subset_adjoin M _ (Set.mem_range_self j)) i
  by_cases hn : x 0 = 0
  · rw [hn,div_zero]; exact (ratioField M x).zero_mem
  rw [div_self hn]; exact (ratioField M x).one_mem

noncomputable def ratioVector (M : Type) [Field M] [Algebra M Ω] (x : Label → Ω)
    (i : Label) : ratioField M x := ⟨x i / x 0,root_ratio_mem M x i⟩

theorem ratio_spec (ha : IndependentSquares a)
    (hx : ∀ i, x i ^ 2 = algebraMap M Ω (a i)) : RootRatios a (ratioVector M x) := by
  have hn : x 0 ≠ 0 := by
    intro he
    have hh := hx 0
    rw [he,zero_pow (by decide : 2 ≠ 0)] at hh
    exact (map_ne_zero _).mpr (ha.ne 0) hh.symm
  refine ⟨Subtype.ext (div_self hn),fun i => ?_⟩
  apply Subtype.ext
  change (x i/x 0)^2 = algebraMap M Ω (a i / a 0)
  rw [div_pow,hx,hx,map_div₀]

theorem ratio_generates (M : Type) [Field M] [Algebra M Ω] (x : Label → Ω) :
    adjoin M (Set.range (ratioVector M x)) = ⊤ := by
  apply lift_injective (ratioField M x)
  rw [lift_adjoin,lift_top]
  refine le_antisymm (adjoin_le_iff.mpr ?_) (adjoin_le_iff.mpr ?_)
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  · rintro _ ⟨j,rfl⟩
    exact subset_adjoin M _ ⟨ratioVector M x j.succ,Set.mem_range_self _,rfl⟩

end Septic
