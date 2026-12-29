import Septic.PointedDescent
import Septic.PointedSum

/-! Записка 49, §6. Если абсцисса образа совпадает с абсциссой Qₓ,
то исходная координата x рациональна над полем определения квартики.
Для семи сопряжённых это невозможно на полном этапе разметки. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {F : IntermediateField k M}
namespace Pointed
variable [CharZero M] {Q : Quartic M} {q x v u z : M} [(pointed Q).IsElliptic]

theorem Graph.mate_rational (g : Graph Q q x v u z) (hq : q^2 = Q 0) (hn : q ≠ 0)
    (hx : x ≠ 0) (hv : v^2 = quarticAt Q x) (hu : u = mateX Q) (hc : ∀ i, Q i ∈ F) :
    x ∈ F := by
  subst u
  have he := g.zero hq hx hv
  have hh := mate_relation (show Q 0 ≠ 0 from hq ▸ pow_ne_zero 2 hn)
  unfold relation at he hh
  have hr : lead Q (mateX Q)*x = 2*middle Q (mateX Q) := by
    apply mul_right_cancel₀ hx
    linear_combination he - hh
  have hl : lead Q (mateX Q) ≠ 0 := by
    intro hl
    have hm := g.middle_ne hq hn hx hv hl
    exact mul_ne_zero (show (2:M) ≠ 0 by norm_num) hm (by rw [← hr,hl,zero_mul])
  have ha : mateX Q ∈ F := F.sub_mem
    (F.div_mem (pow_mem (hc 1) 2) (F.mul_mem (by norm_num) (hc 0))) (hc 2)
  have hb : lead Q (mateX Q) ∈ F :=
    F.sub_mem (pow_mem ha 2) (F.mul_mem (F.mul_mem (by norm_num) (hc 4)) (hc 0))
  have hd : middle Q (mateX Q) ∈ F :=
    F.add_mem (F.mul_mem (hc 1) ha) (F.mul_mem (F.mul_mem (by norm_num) (hc 3)) (hc 0))
  rw [show x = 2*middle Q (mateX Q)/lead Q (mateX Q) by
    rw [eq_div_iff hl,mul_comm,hr]]
  exact F.div_mem (F.mul_mem (by norm_num) hd) hb

theorem sheet_outside (hq : q^2 = Q 0) (hn : q ≠ 0) (hx : x ≠ 0)
    (hv : v^2 = quarticAt Q x) (hc : ∀ i, Q i ∈ F) (ho : x ∉ F) :
    sheet hq hn hx hv ≠ -mate hq hn := by
  intro he
  rw [sheet,mate,Point.neg_some,Point.some.injEq] at he
  exact ho ((graph_image Q hn hx v).mate_rational hq hn hx hv he.1 hc)

end Pointed

variable {E K : IntermediateField k M} {L : IntermediateField K M}
    {a b c : M} {x t : Label → M} {U W : Form M} {z : Row M}

theorem RegularPencil.label_separation [CharZero M] [IsAlgClosed M] [IsGalois K L]
    [IsGalois E M] (h : RegularPencil x t U W z) (hc : ConjugatePairs E x t)
    (hx : RootLabels a b c x) (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L)
    (hρ : PermutesSeven ρ y) (hy : L.val ∘ y = x) (s : FullStage L E) :
    let B := (adjoin E (Set.range z)).restrictScalars k
    (∀ i n, centered U W z i n ∈ B) ∧ (∀ m, x m - residualX U W ∉ B) := by
  intro B
  obtain ⟨π,_⟩ := stage_action ρ y hρ s.tower.le s.inter
  have sb := s.label_stage π h hc
  obtain ⟨σ,hσ⟩ := stage_action ρ y hρ sb.tower.le sb.inter
  obtain ⟨Q,_,he⟩ := h.pointed_data hc
  have hr := (h.descend hc).2.2.1
  have hr' : residualX U W ∈ B :=
    (adjoin E (Set.range z)).algebraMap_mem (⟨_,hr⟩ : E)
  let Y := stageValue L B ∘ y
  have hi : Function.Injective Y := by
    intro i j hh
    apply hx.inj
    rw [← hy]
    exact congrArg (stageField L B).val hh
  refine ⟨fun i n => ?_,fun m hm => ?_⟩
  · rw [← (he i).1]
    exact (Q i n).property
  · have hh : x m ∈ B := by simpa using B.add_mem hm hr'
    rw [← hy] at hh
    exact orbit_outside σ (x := Y) hσ hi m (mem_bot.mpr ⟨⟨_,hh⟩,Subtype.ext rfl⟩)

end Septic.Diagram
