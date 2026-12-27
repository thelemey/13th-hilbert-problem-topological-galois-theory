import Septic.MovingRanks

/-! Записка 43, теорема 1. Эквивалентность пунктов 1 и 3. -/
namespace Septic
open IntermediateField

theorem trdeg_algebraic_three {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra k M] [Algebra E M] [IsScalarTower k E M]
    [Algebra.IsAlgebraic E M] (ht : Algebra.trdeg k E = 3) : Algebra.trdeg k M = 3 := by
  rw [← trdeg_add_eq k E,trdeg_eq_zero (R := E),add_zero,ht]

variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hρ : PermutesSeven ρ x) (hx : Function.Injective x)
    (hf : K.FG) (ht : Algebra.trdeg k K = 3)

include hρ hx hf ht in
theorem tower_iff_rank_rise : SolvableByTower K L ↔ SquareRanks L x 1 3 := by
  refine ⟨fun s => ?_,fun h => solution_of_square_ranks ρ x hρ hx hf ht h (.inl rfl)⟩
  obtain ⟨E,v,π,hπ,D,hd,hs,hj⟩ := (tower_iff_curve_field ρ x hρ hx hf ht).mp s
  let M := stageField L E
  letI := stage_galois L v.tower.le
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  obtain ⟨_,t,_,_,_,hi,hm,hr⟩ := centered_orbit π hπ (stage_injective E hx) D hs hj
  have he : Algebra.trdeg k M = 3 := trdeg_algebraic_three (v.tower.trdeg.trans ht)
  obtain ⟨p,q,hp,hq⟩ := external_arguments E hd he
  have hv := PermutesSeven.moving_pair π hr p q
  exact ⟨E,v,π,_,hπ,hv,moving_ranks hd he hm hi (realizes_constants π hr)
    hp hq (realizes_constants π hv)⟩

theorem septic_rank_rise {a b c : Ω} {z : Label → Ω} (hi : AlgebraicIndependent k ![a,b,c])
    (hz : RootLabels a b c z) (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c z
    let L := septicField k a b c z
    SolvableByTower K L ↔ SquareRanks L (labelIn K z) 1 3 := by
  intro K L
  obtain ⟨_,hg,π,hπ⟩ := septic_group hi hz ht
  have hj : Function.Injective (labelIn K z) := fun _ _ he => hz.inj (congrArg L.val he)
  exact tower_iff_rank_rise π (labelIn K z) hπ hj (oriented_fg k a b c z) (oriented_trdeg hi ht z)

end Septic
