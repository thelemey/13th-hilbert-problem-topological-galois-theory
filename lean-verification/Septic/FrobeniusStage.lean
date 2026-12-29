import Septic.FrobeniusObstruction
import Septic.NinetyCriterion

/-! Записка 54. §6. Достаточное условие на этапе E в общем надполе и следствие для башни над комплексными коэффициентами. -/
namespace Septic.Frobenius
open Ninety IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x : Label → Ω} {X : Label → L} {l : k} {a b c w : Ω} {i : Label}

theorem in_ambient {M : IntermediateField E Ω} [IsGalois E M]
    (π : A7 ≃* (M ≃ₐ[E] M)) {u : Label → M} (hu : PermutesSeven π u)
    (hi : Function.Injective x) (he : ∀ i, (u i).val = x i)
    (hg : GoodPlace π (algebraMap k E l))
    (hw : w ∈ E⟮x i⟯) (hf : Ninety.f (algebraMap k Ω l) w ∈ E) : w ∈ E := by
  have hh : w ∈ (E⟮u i⟯).map M.val := by
    rw [adjoin_map,Set.image_singleton]
    change w ∈ E⟮(u i).val⟯
    rwa [he]
  obtain ⟨r,hr,rfl⟩ := hh
  have hi' : Function.Injective u := fun a b h => hi (by rw [← he,← he,h])
  let s : E := ⟨_,hf⟩
  have hv : Ninety.f (algebraMap E M (algebraMap k E l)) r = algebraMap E M s := by
    apply M.val.injective
    exact map_f M.val.toRingHom _ _
  obtain ⟨z,hz⟩ := GoodPlace.test π hu hi' hr hv hg
  rw [← hz]
  exact z.property

def AtStage (L : IntermediateField K Ω) (X : Label → L) (l : k)
    (E : IntermediateField k Ω) : Prop :=
  ∃ π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E),
    PermutesSeven π (stageValue L E ∘ X) ∧ GoodPlace π (algebraMap k E l)

theorem at_stage [IsGalois K L] (hle : K ≤ E)
    (hi : Function.Injective x) (he : ∀ i, (X i).val = x i)
    (hg : AtStage L X l E) (hw : w ∈ E⟮x i⟯) (hf : Ninety.f (algebraMap k Ω l) w ∈ E) :
    w ∈ E := by
  letI := stage_galois L hle
  obtain ⟨π,hπ,hg⟩ := hg
  exact in_ambient π hπ hi he hg hw hf

theorem exclude_test [IsGalois K L] (hi : Function.Injective x) (he : ∀ i, (X i).val = x i)
    (hg : ∀ E, FullStage L E → AtStage L X l E) (i : Label) : ¬ Test L (x i) l := by
  rintro ⟨E,t,hj,w,hw,hn,hf⟩
  exact hn (at_stage t.le hi he (hg E ⟨t,hj⟩) hw hf)

theorem complex_obstruction [CharZero Ω] [IsAlgClosed Ω] [Algebra ℂ Ω] {l : ℂ}
    (hl : Parameter l) (hi : AlgebraicIndependent ℂ ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg ℂ Ω = 3)
    (hg : ∀ E, FullStage (septicField ℂ a b c x) E →
      AtStage (septicField ℂ a b c x) (labelIn (orientedBase ℂ a b c x) x) l E) :
    ¬ SolvableByTower (orientedBase ℂ a b c x) (septicField ℂ a b c x) := by
  obtain ⟨_,hgalois,_⟩ := septic_group hi hx ht
  rw [complex_criterion hl hi hx ht 0]
  exact exclude_test hx.inj (fun _ => rfl) hg 0

end Septic.Frobenius
