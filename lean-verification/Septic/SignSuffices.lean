import Septic.SignCondition
import Septic.OrbitGenerators

/-! Записка 48, теорема 1. Достаточность линейного теста
на произвольном полном этапе септики. -/
namespace Septic
open IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

def SignStage {K : IntermediateField k Ω} (L : IntermediateField K Ω) (y : Label → L) :=
  ∃ E : IntermediateField k Ω, FullStage L E ∧
    ∃ π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E),
      PermutesSeven π (stageValue L E ∘ y) ∧
      ∃ _ : IsGalois E (stageField L E), SignWitness k E (stageValue L E ∘ y)

theorem septic_of_sign (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    SignStage L (labelIn K x) → SolvableByTower K L := by
  intro K L hw
  obtain ⟨E,s,π,hπ,hg,σ,z,he,_,h⟩ := hw
  obtain ⟨_,hg',ρ,hρ⟩ := septic_group hi hx ht
  have hj : Function.Injective (labelIn K x) := fun _ _ h => hx.inj (congrArg L.val h)
  have hk := oriented_trdeg hi ht x
  obtain ⟨u,hu,hin,hr⟩ := sign_compression π hπ (stage_injective E hj)
    (s.tower.trdeg.trans hk) σ he h
  exact (tower_iff_rank_one ρ _ hρ hj (oriented_fg k a b c x) hk).mpr ⟨E,s,π,u,hπ,hu,hin,hr⟩

end Septic
