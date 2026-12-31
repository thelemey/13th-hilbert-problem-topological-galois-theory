import Septic.SurfacePlane

/-! Записка 23, §6. Описание ортогонального дополнения в примере.
Пара последних коэффициентов (f,g) задаёт проективное направление.
Изотропность исключает точку на бесконечности (1,0). -/
namespace Septic.SurfaceRoots
open Lean.Grind
variable {F : Type} [Field F] {x : Fin 7 → F}

theorem first_trace (h : Moments (tr x)) (a b c d e f g : F) :
    tr x (fun t => t*poly a b c d e f g t) = 7*(-g)-5*e := by
  calc
    _ = tr x (fun t => poly (-g) a (b-g) c d e f t) := by
      apply h.on_roots
      intro t ht
      apply sub_zero
      calc
        _ = g*(t^7+t^2+1) := by unfold poly; grind
        _ = 0 := by rw [ht]; grind
    _ = _ := h.eval _ _ _ _ _ _ _

theorem second_trace (h : Moments (tr x)) (a b c d e f g : F) :
    tr x (fun t => t^2*poly a b c d e f g t) = 7*(-f)-5*d := by
  calc
    _ = tr x (fun t => poly (-f) (-g) (a-f) (b-g) c d e t) := by
      apply h.on_roots
      intro t ht
      apply sub_zero
      calc
        _ = (f+g*t)*(t^7+t^2+1) := by unfold poly; grind
        _ = 0 := by rw [ht]; grind
    _ = _ := h.eval _ _ _ _ _ _ _

def offset (p : F → F) (b c t : F) := 35*p t-35*b*t-35*c*t^2

theorem project (h : Moments (tr x)) (a b c d e f g : F)
    (h₀ : tr x (poly a b c d e f g) = 0)
    (h₁ : tr x (fun t => t*poly a b c d e f g t) = 0)
    (h₂ : tr x (fun t => t^2*poly a b c d e f g t) = 0) (t : F) :
    offset (poly a b c d e f g) b c t =
      g*scaled 0 t + f*(scaled 1 t-scaled 0 t) := by
  rw [first_trace h] at h₁
  rw [second_trace h] at h₂
  have hh : 7*a-5*f = 0 := (h.eval a b c d e f g).symm.trans h₀
  apply sub_zero
  calc
    _ = 5*(7*a-5*f)-7*t^3*(7*(-f)-5*d)-7*t^4*(7*(-g)-5*e) := by
      clear h₁ h₂ hh
      unfold offset poly scaled
      grind
    _ = 0 := by rw [hh,h₁,h₂]; grind

theorem norm_offset (p : F → F) (b c : F)
    (h₂ : tr x (fun t => t^2) = 0) (h₃ : tr x (fun t => t^3) = 0)
    (h₄ : tr x (fun t => t^4) = 0)
    (h₁ : tr x (fun t => t*p t) = 0) (hs : tr x (fun t => t^2*p t) = 0)
    (hp : tr x (fun t => (p t)^2) = 0) :
    tr x (fun t => (offset p b c t)^2) = 0 := by
  calc
    _ = 35^2*(tr x (fun t => (p t)^2)+b^2*tr x (fun t => t^2)+c^2*tr x (fun t => t^4)
          - 2*b*tr x (fun t => t*p t)-2*c*tr x (fun t => t^2*p t)
          + 2*b*c*tr x (fun t => t^3)) := by
      clear h₁ h₂ h₃ h₄ hs hp
      unfold tr offset
      grind
    _ = 0 := by rw [h₂,h₃,h₄,h₁,hs,hp]; grind

theorem direction (h : Moments (tr x)) :
    2*tr x (fun t => (scaled 1 t-scaled 0 t)^2) = 3500 := by
  calc
    _ = tr x (fun t => (scaled 1 t)^2)+tr x (fun t => (scaled (-1) t)^2) -
        2*tr x (fun t => (scaled 0 t)^2) := by
      have hh : (fun t : F => (scaled (-1) t)^2) =
          fun t => (2*scaled 0 t-scaled 1 t)^2 := by
        funext t
        have h₀ : scaled (-1) t = 2*scaled 0 t-scaled 1 t := by unfold scaled; grind
        rw [h₀]
      rw [hh]
      unfold tr
      grind
    _ = _ := by
      rw [norm_trace h,norm_trace h,norm_trace h]
      unfold norm
      grind

theorem finite_direction (h : Moments (tr x)) (p : F → F) (b c f g : F)
    (hn : (3500:F) ≠ 0)
    (he : ∀ t, offset p b c t = g*scaled 0 t+f*(scaled 1 t-scaled 0 t))
    (hz : tr x (fun t => (offset p b c t)^2) = 0) :
    ∃ u, (∀ t, 35*p t = 35*b*t+tailVector u c g t) ∧
      (g = 0 ∨ tr x (fun t => (scaled u t)^2) = 0) := by
  have hfg : ∃ u, f = g*u := by
    by_cases hg : g = 0
    · have h₀ := scale_trace x (f*f) (fun t => (offset p b c t)^2)
        (fun t => (scaled 1 t-scaled 0 t)^2) (fun t => by simp only [he,hg]; grind)
      have hd : tr x (fun t => (scaled 1 t-scaled 0 t)^2) ≠ 0 := by
        intro ht
        have hh := direction h
        rw [ht] at hh
        exact hn (by rw [← hh]; grind)
      rw [hz] at h₀
      have hf := (Field.of_mul_eq_zero h₀.symm).resolve_right hd
      exact ⟨0,by rw [(Field.of_mul_eq_zero hf).elim id id]; grind⟩
    refine ⟨g⁻¹*f,?_⟩
    rw [← Semiring.mul_assoc,show g*g⁻¹ = 1 by grind]
    grind
  obtain ⟨u,rfl⟩ := hfg
  have hu (t : F) : offset p b c t = g*scaled u t := by
    rw [he]
    unfold scaled
    grind
  refine ⟨u,?_,?_⟩
  · intro t
    have hh := hu t
    unfold offset at hh
    unfold tailVector
    grind
  · by_cases hg : g = 0
    · exact Or.inl hg
    have hh := scale_trace x (g*g) (fun t => (offset p b c t)^2)
      (fun t => (scaled u t)^2) (fun t => by simp only [hu]; grind)
    rw [hz] at hh
    have hn' : g*g ≠ 0 := fun h' => hg ((Field.of_mul_eq_zero h').elim id id)
    exact Or.inr (cancel_factor hn' hh.symm)

end Septic.SurfaceRoots
