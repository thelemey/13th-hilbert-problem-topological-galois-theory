import Septic.SurfaceTrace

/-! Записка 23, §6. В обеих изотропных плоскостях из примера
уравнение кубики и производная по первой координате уже выделяют
единственную проективную точку. -/
namespace Septic.SurfaceRoots
open Lean.Grind
variable {F : Type} [Field F] {x : Fin 7 → F}

theorem scale_trace (x : Fin 7 → F) (a : F) (f g : F → F)
    (h : ∀ t, f t = a*g t) : tr x f = a*tr x g := by
  unfold tr
  rw [h,h,h,h,h,h,h]
  grind

theorem trace_add (x : Fin 7 → F) (a b : F) (f g : F → F) :
    tr x (fun t => a*f t+b*g t) = a*tr x f+b*tr x g := by
  unfold tr
  grind

theorem third_power (x : Fin 7 → F) (a : F) (g : F → F) :
    tr x (fun t => (a*t+g t)^3) = a^3*tr x (fun t => t^3) +
      3*a^2*tr x (fun t => t^2*g t) + 3*a*tr x (fun t => t*(g t)^2) + tr x (fun t => (g t)^3) := by
  unfold tr
  grind

theorem second_power (x : Fin 7 → F) (a : F) (g : F → F) :
    tr x (fun t => t*(a*t+g t)^2) = a^2*tr x (fun t => t^3) +
      2*a*tr x (fun t => t^2*g t) + tr x (fun t => t*(g t)^2) := by
  unfold tr
  grind

def tailVector (u b c t : F) := 35*b*t^2+c*scaled u t

theorem orthogonal (h : Moments (tr x)) (u b c : F) :
    tr x (fun t => t^2*tailVector u b c t) = 0 := by
  have h₄ : tr x (fun t => t^4) = 0 := by
    calc
      _ = tr x (fun t => poly 0 0 0 0 1 0 0 t) := by
        apply h.on_roots
        intro t _
        unfold poly
        grind
      _ = 0 := by rw [h.eval]; grind
  calc
    _ = tr x (fun t => 35*b*t^4+c*(t^2*scaled u t)) := by
      apply h.on_roots
      intro t _
      unfold tailVector
      grind
    _ = _ := by
      rw [trace_add x (35*b) c (fun t => t^4) (fun t => t^2*scaled u t),h₄,orthogonal_two h]
      grind

theorem cancel_factor {u v : F} (hu : u ≠ 0) (h : u*v = 0) : v = 0 :=
  (Field.of_mul_eq_zero h).resolve_left hu

theorem plane (h : Moments (tr x)) (u b c : F)
    (h₅ : tr x (fun t => t^5) = -5)
    (h7 : (7:F) ≠ 0) (h49 : (49:F) ≠ 0)
    (h35 : (35:F) ≠ 0) (hm : (-5:F) ≠ 0)
    (hn : (56373175082792932565906250 : F) ≠ 0)
    (hu : tr x (fun t => (scaled u t)^2) = 0)
    (hq : tr x (fun t => t*(tailVector u b c t)^2) = 0)
    (hr : tr x (fun t => (tailVector u b c t)^3) = 0) :
    b = 0 ∧ c = 0 := by
  by_cases hc : c = 0
  · have hh := scale_trace x ((35*b)^2) (fun t => t*(tailVector u b c t)^2)
      (fun t => t^5) (fun t => by unfold tailVector; rw [hc]; grind)
    rw [hq,h₅] at hh
    have hf := (Field.of_mul_eq_zero hh.symm).resolve_right hm
    rw [show (35*b)^2 = (35*b)*(35*b) by grind] at hf
    exact ⟨cancel_factor h35 ((Field.of_mul_eq_zero hf).elim id id),hc⟩
  let d := c⁻¹*b
  have hcd : c*d = b := by
    unfold d
    rw [← Semiring.mul_assoc,show c*c⁻¹ = 1 by grind]
    grind
  have he (t : F) : tailVector u b c t = c*(35*d*t^2+scaled u t) := by
    unfold tailVector
    calc
      _ = 35*(c*d)*t^2+c*scaled u t := by rw [hcd]
      _ = _ := by grind
  have h₂ := scale_trace x (c*c) (fun t => t*(tailVector u b c t)^2)
    (fun t => t*(35*d*t^2+scaled u t)^2) (fun t => by simp only [he]; grind)
  have h₃ := scale_trace x (c*(c*c)) (fun t => (tailVector u b c t)^3)
    (fun t => (35*d*t^2+scaled u t)^3) (fun t => by simp only [he]; grind)
  rw [hq] at h₂
  rw [hr] at h₃
  have hv := cancel_factor hc (cancel_factor hc (show c*(c*tr x
    (fun t => t*(35*d*t^2+scaled u t)^2)) = 0 by rw [← Semiring.mul_assoc]; exact h₂.symm))
  rw [Semiring.mul_assoc c (c*c)] at h₃
  have hz := cancel_factor hc h₃.symm
  rw [Semiring.mul_assoc] at hz
  exact False.elim (separate h u d (fun _ => cancel_factor h7) (fun _ => cancel_factor h49)
    hn hu hv (cancel_factor hc (cancel_factor hc hz)))

theorem singular (h : Moments (tr x)) (u a b c : F)
    (h₃ : tr x (fun t => t^3) = 0) (h₅ : tr x (fun t => t^5) = -5)
    (h7 : (7:F) ≠ 0) (h49 : (49:F) ≠ 0)
    (h35 : (35:F) ≠ 0) (hm : (-5:F) ≠ 0)
    (hn : (56373175082792932565906250 : F) ≠ 0)
    (hu : tr x (fun t => (scaled u t)^2) = 0)
    (hd : tr x (fun t => t*(a*t+tailVector u b c t)^2) = 0)
    (hp : tr x (fun t => (a*t+tailVector u b c t)^3) = 0) :
    b = 0 ∧ c = 0 := by
  rw [second_power x a (tailVector u b c),h₃,orthogonal h] at hd
  rw [third_power x a (tailVector u b c),h₃,orthogonal h] at hp
  have hq : tr x (fun t => t*(tailVector u b c t)^2) = 0 := by grind
  rw [hq] at hp
  exact plane h u b c h₅ h7 h49 h35 hm hn hu hq (by grind)

end Septic.SurfaceRoots
