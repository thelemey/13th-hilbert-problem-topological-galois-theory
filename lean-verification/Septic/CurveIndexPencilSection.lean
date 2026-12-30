import Septic.CurveIndexSpecializePencil
import Septic.CurveIndexMarkField
import Septic.NinetySmallAction

/-! Записка 04. §7. Сечение над исходными константами и доминантность карты на заданную кривую. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Ninety IntermediateField Module
open scoped Classical IntermediateField
variable {k P N : Type} [Field k] [Field P] [Field N] [Algebra k P] [Algebra k N]
    [Algebra P N] [IsScalarTower k P N] {τ : A7 →* (P ≃ₐ[k] P)}
    {j : ℕ} {y : N} {w : Label → N}

theorem pencil_section [IsAlgClosed k] [CharZero k] [CharZero P] [Algebra ℚ k]
    (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k)
    (hf : (⊤ : IntermediateField k P).FG) (hi : Function.Injective τ) (hj : j = 1 ∨ j = 2) :
    ∃ (N : IntermediateField P (AlgebraicClosure P)) (s : N) (z : Label → N),
      PencilSection τ j s z := by
  obtain ⟨F,_,_,_,_,_,u,B,σ,q,hu,hb,hP,hσ,he,hq,hq'⟩ := small_action hk hf hi
  letI : CharZero F := ⟨by
    intro m n h
    have hh := congrArg (algebraMap F k) h
    simpa only [map_natCast,Nat.cast_inj] using hh⟩
  obtain ⟨M,s,z,_,m⟩ := pencil_exists F hj
  letI : CharZero M := charZero_of_injective_algebraMap (algebraMap F M).injective
  obtain ⟨T,_,_,_,_,r,y,w,hw,hin,hy,hr,hd,ha⟩ := m.product hσ
  letI : CharZero T := charZero_of_injective_algebraMap (algebraMap F T).injective
  have hc (g : A7) (a : B) : τ g (algebraMap B P a) = algebraMap B P (σ g a) := (he g a).symm
  exact specialize_pencil hu hb hP hc hq hq' hj hw hin hy hr hd ha

omit [IsScalarTower k P N] in
theorem PencilSection.trans [IsAlgClosed k] (h : PencilSection τ j y w) : Transcendental k y := by
  intro ha
  have hj := h.shape
  have hu := (pencil_at h.equation 0).algebraic (by omega) ha
  have hm := mem_algebraicClosure_iff.mpr hu
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k N)] at hm
  obtain ⟨c,hc⟩ := mem_bot.mp hm
  obtain ⟨g,hg⟩ := moveLabel 0 1
  obtain ⟨ν,_,hv⟩ := h.lifts g
  have hh := hv 0
  rw [hg,← hc,ν.commutes,hc] at hh
  exact (by decide : (0:Label) ≠ 1) (h.inj hh)

omit [IsScalarTower k P N] in
theorem PencilSection.model [IsAlgClosed k] (h : PencilSection τ j y w) :
    ∃ t : labelField k w, t.val = y ∧ PencilModel k j t (labelIn k w) :=
  pencil_subfield h.shape h.trans h.equation

end Septic.CurveIndex
