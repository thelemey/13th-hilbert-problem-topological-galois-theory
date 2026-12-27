import Septic.OrbitTransfer
import Septic.SepticGroup

/-! Степень одного корня в объёмлющем поле над произвольной
базой, линейно свободной от поля разложения. -/
namespace Septic
open IntermediateField Polynomial

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E : IntermediateField k Ω} {L : IntermediateField K Ω}

theorem stage_degree [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hρ : ∀ g i, ρ g (x i) = x (g • i)) (hx : Function.Injective x)
    (h : K ≤ E) (hi : E ⊓ L.restrictScalars k = K) (i : Label) :
    (minpoly E (x i : Ω)).natDegree = 7 := by
  letI := stage_galois L h
  obtain ⟨π,hπ⟩ := stage_action ρ x hρ h hi
  let j := (stageField L E).val
  let y := stageValue L E ∘ x
  change (minpoly E (j (y i))).natDegree = _
  rw [minpoly.algHom_eq j j.injective,← IntermediateField.adjoin.finrank
    (IsGalois.integral E (y i))]
  exact degree_seven π (x := y) hπ (stage_injective E hx) i

variable [CharZero Ω] [IsAlgClosed Ω] {a b c : Ω} {x : Label → Ω}

theorem septic_stage_degree (h : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) {B : IntermediateField (orientedBase k a b c x) Ω}
    (hi : B.restrictScalars k ⊓ (septicField k a b c x).restrictScalars k =
      orientedBase k a b c x) (i : Label) : (minpoly B (x i)).natDegree = 7 := by
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group h hx ht
  let L := septicField k a b c x
  let u := labelIn (orientedBase k a b c x) x
  have hu : Function.Injective u := fun _ _ he => hx.inj (congrArg L.val he)
  exact stage_degree ρ u hρ hu (base_le B) hi i

end Septic
