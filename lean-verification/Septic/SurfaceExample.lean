import Septic.SurfaceSpan
import Septic.SurfaceInterpolate

/-! Записка 23, §6. В примере условие принадлежности одной из
плоскостей выводится из скалярных произведений. -/
namespace Septic.SurfaceRoots
open Lean.Grind
variable {F : Type} [Field F] {x : Fin 7 → F}

structure TestPoint (x : Fin 7 → F) : Prop where
  roots : ∀ i, (x i)^7+(x i)^2+1 = 0
  distinct : ∀ i j, x i = x j → i = j
  one : tr x (fun t => t) = 0
  two : tr x (fun t => t^2) = 0
  three : tr x (fun t => t^3) = 0
  four : tr x (fun t => t^4) = 0
  five : tr x (fun t => t^5) = -5
  six : tr x (fun t => t^6) = 0

structure Constants (F : Type) [Field F] : Prop where
  seven : (7:F) ≠ 0
  fortyNine : (49:F) ≠ 0
  scale : (35:F) ≠ 0
  fifth : (-5:F) ≠ 0
  direction : (3500:F) ≠ 0
  resultant : (56373175082792932565906250:F) ≠ 0

theorem TestPoint.trace (h : TestPoint x) : Moments (tr x) :=
  moments x h.roots h.one h.two h.three h.four h.five h.six

theorem no_tail (h : TestPoint x) (hc : Constants F) (u a b c : F)
    (hu : c = 0 ∨ tr x (fun t => (scaled u t)^2) = 0)
    (hd : tr x (fun t => t*(a*t+tailVector u b c t)^2) = 0)
    (hp : tr x (fun t => (a*t+tailVector u b c t)^3) = 0) :
    b = 0 ∧ c = 0 := by
  rcases hu with hz|hz
  · rw [second_power x a (tailVector u b c),h.three,orthogonal h.trace] at hd
    have hq : tr x (fun t => t*(tailVector u b c t)^2) = 0 := by grind
    have he := scale_trace x ((35*b)^2) (fun t => t*(tailVector u b c t)^2)
      (fun t => t^5) (fun t => by unfold tailVector; rw [hz]; grind)
    rw [hq,h.five] at he
    have hf := (Field.of_mul_eq_zero he.symm).resolve_right hc.fifth
    rw [show (35*b)^2 = (35*b)*(35*b) by grind] at hf
    exact ⟨cancel_factor hc.scale ((Field.of_mul_eq_zero hf).elim id id),hz⟩
  exact singular h.trace u a b c h.three h.five hc.seven hc.fortyNine hc.scale
    hc.fifth hc.resultant hz hd hp

theorem polynomial_case (h : TestPoint x) (hc : Constants F) (a b c d e f g : F)
    (h₀ : tr x (poly a b c d e f g) = 0)
    (h₁ : tr x (fun t => t*poly a b c d e f g t) = 0)
    (h₂ : tr x (fun t => t^2*poly a b c d e f g t) = 0)
    (hq : tr x (fun t => (poly a b c d e f g t)^2) = 0)
    (hr : tr x (fun t => t*(poly a b c d e f g t)^2) = 0)
    (hs : tr x (fun t => (poly a b c d e f g t)^3) = 0) :
    ∀ t, poly a b c d e f g t = b*t := by
  let p := poly a b c d e f g
  have hn := norm_offset p b c h.two h.three h.four h₁ h₂ hq
  obtain ⟨u,he,hu⟩ := finite_direction h.trace p b c f g hc.direction
    (project h.trace a b c d e f g h₀ h₁ h₂) hn
  let Y := fun t => 35*b*t+tailVector u c g t
  have hd : tr x (fun t => t*(Y t)^2) = 0 := by
    have ht := scale_trace x (35^2) (fun t => t*(Y t)^2)
      (fun t => t*(p t)^2) (fun t => by simp only [Y,← he]; grind)
    rw [ht]
    change tr x (fun t => t*(p t)^2) = 0 at hr
    rw [hr]
    grind
  have hp : tr x (fun t => (Y t)^3) = 0 := by
    have ht := scale_trace x (35^3) (fun t => (Y t)^3)
      (fun t => (p t)^3) (fun t => by simp only [Y,← he]; grind)
    rw [ht]
    change tr x (fun t => (p t)^3) = 0 at hs
    rw [hs]
    grind
  obtain ⟨hz,hg⟩ := no_tail h hc u (35*b) c g hu hd hp
  intro t
  apply sub_zero
  apply cancel_factor hc.scale
  change 35*(p t-b*t) = 0
  have ht := he t
  unfold tailVector at ht
  rw [hz,hg] at ht
  grind

end Septic.SurfaceRoots
