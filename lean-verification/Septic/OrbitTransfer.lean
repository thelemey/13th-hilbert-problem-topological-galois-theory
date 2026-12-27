import Septic.SepticTheta
import Septic.SmallStage

/-! Записка 41, §9. Перенос произвольного образующего на больший
этап. Орбита определяется значением в одной метке. -/
namespace Septic
open Polynomial IntermediateField MulAction
open scoped IntermediateField

section Orbit
variable {E M : Type} [Field E] [Field M] [Algebra E M]
    (π : A7 ≃* (M ≃ₐ[E] M)) {x y : Label → M} (hπ : PermutesSeven π x)
    (hy : PermutesSeven π y)

include hπ hy in
theorem orbit_ext (i : Label) (he : x i = y i) : x = y := by
  funext j
  obtain ⟨g,hg⟩ := moveLabel i j
  rw [← hg,← hπ g i,← hy g i,he]

include hπ hy in
theorem orbit_polynomial [IsGalois E M] (hx : Function.Injective x) (hi : Function.Injective y) :
    ∃ P : E[X], ∀ j, aeval (x j) P = y j := by
  obtain ⟨g,hg⟩ := moveLabel 0 1
  obtain ⟨P,_,_,hp⟩ := polynomial_of_stabilizer π hπ hx 0 (z := y 0)
    (fun a ha => (hy a 0).trans (congrArg y (mem_stabilizer_iff.mp ha)))
    ⟨g,by rw [hy g 0,hg]; exact hi.ne (by decide)⟩
  refine ⟨P,fun j => ?_⟩
  obtain ⟨a,ha⟩ := moveLabel 0 j
  rw [← ha,← hπ a 0,aeval_algHom_apply,hp,hy]

include hπ in
theorem orbit_outside (hx : Function.Injective x) (i : Label) :
    x i ∉ (⊥ : IntermediateField E M) := by
  intro he
  obtain ⟨a,ha⟩ := mem_bot.mp he
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨g,hg⟩ := moveLabel i j
  have hh := (π g).commutes a
  rw [ha,hπ g i,hg] at hh
  exact hj (hx hh)

end Orbit

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω]
    {K E F : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x : Label → L} {π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)}
    (hπ : PermutesSeven π (stageValue L E ∘ x)) (hx : Function.Injective x)

omit [CharZero Ω] in
theorem stage_injective (E : IntermediateField k Ω) (hx : Function.Injective x) :
    Function.Injective (stageValue L E ∘ x) :=
  fun _ _ he => hx (Subtype.ext (congrArg (fun z : stageField L E => (z : Ω)) he))

include hπ hx in
theorem transfer_orbit [IsGalois E (stageField L E)] (le : E ≤ F)
    {τ : A7 ≃* (stageField L F ≃ₐ[F] stageField L F)}
    (hτ : PermutesSeven τ (stageValue L F ∘ x))
    {y : Label → stageField L E} (hy : PermutesSeven π y) (hi : Function.Injective y) :
    ∃ w : Label → stageField L F, PermutesSeven τ w ∧ Function.Injective w ∧
      (∀ j, (w j : Ω) = (y j : Ω)) ∧ (theta k w = 0 ↔ theta k y = 0) := by
  obtain ⟨P,hP⟩ := orbit_polynomial π hπ hy (stage_injective E hx) hi
  let Q := P.map (inclusion le).toRingHom
  let w (j : Label) := aeval (stageValue L F (x j)) Q
  have hw (j : Label) : (w j : Ω) = (y j : Ω) := by
    change (stageField L F).val (aeval (stageValue L F (x j)) Q) = (stageField L E).val (y j)
    rw [← hP j,← aeval_algHom_apply,← aeval_algHom_apply]
    unfold Q
    rw [aeval_def,eval₂_map]
    rfl
  refine ⟨w,?_,?_,hw,?_⟩
  · intro g j
    have hh := hτ g j
    simp only [Function.comp_apply] at hh
    unfold w
    rw [← hh,aeval_algHom_apply]
  · intro i j he
    apply hi
    apply Subtype.ext
    rw [← hw,← hw,he]
  · rw [← theta_zero_map ((stageField L F).val.restrictScalars k) w,
        ← theta_zero_map ((stageField L E).val.restrictScalars k) y]
    rw [show ((stageField L F).val.restrictScalars k) ∘ w =
        ((stageField L E).val.restrictScalars k) ∘ y from funext hw]

end Septic
