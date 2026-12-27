import Septic.SquareGenus
import Septic.RadicalDegree

/-! Записка 45. Допускается произвольная конечная подготовка
с сохранением A₇. Присоединение ещё одного квадратного корня —
допустимый шаг, сохраняющий группу. -/
namespace Septic
open IntermediateField Polynomial Module
open scoped IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E B : IntermediateField k Ω} {L : IntermediateField K Ω}
    {M : IntermediateField B Ω} {π : A7 ≃* (M ≃ₐ[B] M)}
    {x y : Label → M} {z : Label → Ω} {P Q : E[X]}

variable [CharZero k] [CharZero Ω] [IsAlgClosed k] [IsAlgClosed Ω]
    [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) {t : Label → L} (hρ : PermutesSeven ρ t)
    (hle : K ≤ E) (he : E ⊓ L.restrictScalars k = K)
include hρ hle he

omit [CharZero k] [IsAlgClosed k] [CharZero Ω] [IsAlgClosed Ω] in
theorem prepare_root {u : Ω} (hu : u^2 ∈ E) :
    let D := E⟮u⟯
    FiniteDimensional E D ∧ finrank E D ≤ 2 ∧
    D.restrictScalars k ⊓ L.restrictScalars k = K := by
  intro D
  obtain ⟨hd,hb⟩ := radical_simple (u := u) (b := (⟨u^2,hu⟩ : E)) rfl
  obtain ⟨π,_⟩ := stage_action ρ t hρ hle he
  letI := stage_galois L hle
  have hh := small_meet _ D π (hb.trans_lt (by decide))
  have hl : E ≤ D.restrictScalars k := fun a ha => D.algebraMap_mem (⟨a,ha⟩ : E)
  refine ⟨hd,hb,le_antisymm ?_ (le_inf (hle.trans hl) (base_le L))⟩
  intro a ha
  have hm : a ∈ D ⊓ stageField L E :=
    ⟨ha.1,subset_adjoin E (L : Set Ω) ha.2⟩
  rw [hh] at hm
  obtain ⟨b,rfl⟩ := mem_bot.mp hm
  exact he.le (show algebraMap E Ω b ∈ E ⊓ L.restrictScalars k from ⟨b.property,ha.2⟩)

theorem prepare_genus (hi : Function.Injective t) (hf : E.FG) (ht : Algebra.trdeg k Ω = 3)
    (hh : Hamilton (L.val ∘ t)) (hr : crossRank k (L.val ∘ t) = 3)
    (h : FractionValues P Q (L.val ∘ t) z) (hp : P.natDegree ≤ 2) (hq : Q.natDegree ≤ 2)
    (hz : crossRank k z = 2) :
    ∃ u : Ω, u^2 ∈ E ∧
      let D := E⟮u⟯
      let A := D.restrictScalars k
      FiniteDimensional E D ∧ finrank E D ≤ 2 ∧ Step E A ∧ A ⊓ L.restrictScalars k = K ∧
        OneSquare A (t 0 : Ω) (z 0) ∧
        15 ≤ targetGenus ((stageField L A).val.restrictScalars k) z := by
  obtain ⟨π,hπ⟩ := stage_action ρ t hρ hle he
  have hv : PermutesSeven π (stageValue L E ∘ t) := hπ
  have hg : FractionValues P Q ((stageField L E).val ∘ (stageValue L E ∘ t)) z := h
  obtain ⟨w,hw,hw'⟩ := hg.transport le_rfl hv
  have hn : z 0 ∉ E := by
    rw [← hw'] at hz ⊢
    exact outside_of_rank hw hz
  obtain ⟨u,hu,hs⟩ := h.square_root_form hp hq hn
  let A := E⟮u⟯.restrictScalars k
  obtain ⟨hd,hb,ha⟩ := prepare_root ρ hρ hle he hu
  have hl : E ≤ A := fun a ha => E⟮u⟯.algebraMap_mem (⟨a,ha⟩ : E)
  obtain ⟨τ,hτ⟩ := stage_action ρ t hρ (hle.trans hl) ha
  have hw : PermutesSeven τ (stageValue L A ∘ t) := hτ
  have hs' : OneSquare A (t 0 : Ω) (z 0) :=
    hs A hl (mem_adjoin_simple_self E u) (orbit_outside_stage hw (stage_injective A hi))
  have hA : A.FG := by
    unfold A
    rw [restrictScalars_adjoin_eq_sup]
    exact fg_sup hf (fg_adjoin_of_finite (Set.finite_singleton _))
  letI := stage_galois L (hle.trans hl)
  refine ⟨u,hu,hd,hb,?_,ha,hs',square_genus hw (stage_injective A hi) hh hr ht hA hl h hz hs'⟩
  apply quadratic_step (0 : E) (⟨-(u^2),E.neg_mem hu⟩ : E)
  change u^2 + (0:Ω)*u + -(u^2) = 0
  ring

end Septic
