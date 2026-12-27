import Septic.RatioQuotient
import Septic.RootRanks

/-! Записка 43, теорема 1. Обе крайние смены ранга равносильны
разрешимости. Септика задана независимыми параметрами. -/
namespace Septic
open IntermediateField

theorem algebraic_after_three {k M Ω : Type} [Field k] [Field M] [Field Ω]
    [Algebra k M] [Algebra M Ω] [Algebra k Ω] [IsScalarTower k M Ω]
    (hm : Algebra.trdeg k M = 3) (ho : Algebra.trdeg k Ω = 3) :
    Algebra.IsAlgebraic M Ω := by
  apply trdeg_eq_zero_iff.mp
  by_contra hn
  have hh := add_le_add hm.ge (Cardinal.one_le_iff_ne_zero.mpr hn)
  rw [trdeg_add_eq,ho] at hh
  norm_num at hh

variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L]

set_option maxHeartbeats 600000 in
theorem tower_iff_rank_drop (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hρ : PermutesSeven ρ x) (hx : Function.Injective x) (hf : K.FG)
    (ht : Algebra.trdeg k K = 3) (ho : Algebra.trdeg k Ω = 3) :
    SolvableByTower K L ↔ SquareRanks L x 3 1 := by
  refine ⟨fun sol => ?_,fun h => solution_of_square_ranks ρ x hρ hx hf ht h (.inr rfl)⟩
  obtain ⟨E,s,π,t,p,q,hπ,h⟩ := radical_stage ρ x hρ hx hf ht sol
  let M := stageField L E
  letI := stage_galois L s.tower.le
  have he := s.tower.trdeg.trans ht
  have hm : Algebra.trdeg k M = 3 := trdeg_algebraic_three he
  letI : IsScalarTower k M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := algebraic_after_three hm ho
  obtain ⟨B,C,_,_,_,hc,τ,hτ,y,hy,hi,c,hn,hw⟩ := extract_moving ρ x hρ hx s π hπ he h
  obtain ⟨hr,hj,D,hd,_,hD,hp,hq,hs⟩ := h
  let j := (stageField L C).val.restrictScalars k
  obtain ⟨h₁,h₂⟩ := root_ranks hd hm hD hj (realizes_constants π hr) hp hq hs hn (w := j ∘ y) hw
  refine ⟨C,hc,τ,y,hτ,hy,hi,?_,?_⟩
  · exact (crossRank_map j y).symm.trans h₁
  · rw [← crossRank_map j]
    have hh : j ∘ (fun i => y i^2) = fun i => (j (y i))^2 := funext fun _ => map_pow _ _ _
    rw [hh]
    exact h₂

theorem septic_extreme_ranks {a b c : Ω} {z : Label → Ω} (hi : AlgebraicIndependent k ![a,b,c])
    (hz : RootLabels a b c z) (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c z
    let L := septicField k a b c z
    let x := labelIn K z
    (SolvableByTower K L ↔ SquareRanks L x 3 1) ∧
    (SolvableByTower K L ↔ SquareRanks L x 1 3) := by
  intro K L x
  obtain ⟨_,hg,π,hπ⟩ := septic_group hi hz ht
  have hj : Function.Injective x := fun _ _ he => hz.inj (congrArg L.val he)
  exact ⟨tower_iff_rank_drop π x hπ hj (oriented_fg k a b c z) (oriented_trdeg hi ht z) ht,
    septic_rank_rise hi hz ht⟩

end Septic
