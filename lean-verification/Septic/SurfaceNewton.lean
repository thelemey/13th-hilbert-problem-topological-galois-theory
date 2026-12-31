import Septic.SurfaceLead
import Septic.SurfaceNoLinePlane

/-! Записка 23, §6. Первые шесть степенных сумм следуют
из уравнения септики и различности корней. -/
namespace Septic.SurfaceRoots
open Lean.Grind
variable {F : Type} [Field F] {x : Fin 7 → F}

def sparse (a b c t : F) := t^7+a*t^2+b*t+c

def difference (a b t r : F) :=
  t^6+t^5*r+t^4*r^2+t^3*r^3+t^2*r^4+t*r^5+r^6+a*(t+r)+b

theorem at_roots {a b c : F} (h : ∀ i, sparse a b c (x i) = 0)
    (hi : ∀ i j, x i = x j → i = j) (i j : Fin 7) :
    difference a b (x i) (x j) = if j = i then 7*(x i)^6+2*a*x i+b else 0 := by
  by_cases hj : j = i
  · subst j
    rw [if_pos rfl]
    unfold difference
    grind
  rw [if_neg hj]
  have hn : x i-x j ≠ 0 := fun he => hj (hi j i (by grind))
  apply cancel_factor hn
  calc
    _ = sparse a b c (x i)-sparse a b c (x j) := by
      unfold difference sparse
      grind
    _ = 0 := by rw [h,h]; grind

theorem diagonal {a b c : F} (h : ∀ i, sparse a b c (x i) = 0)
    (hi : ∀ i j, x i = x j → i = j) (i : Fin 7) :
    tr x (difference a b (x i)) = 7*(x i)^6+2*a*x i+b := by
  unfold tr
  simp only [at_roots h hi]
  have hor : ∀ j : Fin 7, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 :=
    by decide
  rcases hor i with h'|h'|h'|h'|h'|h'|h' <;> subst i <;> simp <;> grind

theorem row (x : Fin 7 → F) (a b t : F) :
    tr x (difference a b t) =
      7*t^6+2*a*t+b+(tr x (fun r => r)*t^5+tr x (fun r => r^2)*t^4+
        tr x (fun r => r^3)*t^3+tr x (fun r => r^4)*t^2+
        (tr x (fun r => r^5)+5*a)*t+(tr x (fun r => r^6)+a*tr x (fun r => r)+6*b)) := by
  unfold tr difference
  grind

theorem sparse_sums {a b c : F} (h : ∀ i, sparse a b c (x i) = 0)
    (hi : ∀ i j, x i = x j → i = j) :
    tr x (fun r => r) = 0 ∧ tr x (fun r => r^2) = 0 ∧ tr x (fun r => r^3) = 0 ∧
    tr x (fun r => r^4) = 0 ∧ tr x (fun r => r^5) = -5*a ∧ tr x (fun r => r^6) = -6*b := by
  have he (i : Fin 7) :
      tr x (fun r => r)*(x i)^5+tr x (fun r => r^2)*(x i)^4+
      tr x (fun r => r^3)*(x i)^3+tr x (fun r => r^4)*(x i)^2+
      (tr x (fun r => r^5)+5*a)*x i+(tr x (fun r => r^6)+a*tr x (fun r => r)+6*b) = 0 := by
    have hh := diagonal h hi i
    rw [row] at hh
    grind
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := degree_five x hi he
  rw [h₁] at h₆
  exact ⟨h₁,h₂,h₃,h₄,by grind,by grind⟩

theorem test_point (h : ∀ i, (x i)^7+(x i)^2+1 = 0)
    (hi : ∀ i j, x i = x j → i = j) : TestPoint x := by
  have hh (i) : sparse 1 0 1 (x i) = 0 := by
    unfold sparse
    have := h i
    grind
  obtain ⟨p,q,r,s,t,u⟩ := sparse_sums hh hi
  exact ⟨h,hi,p,q,r,s,by grind,by grind⟩

end Septic.SurfaceRoots

namespace Septic.SurfaceIsotropic
open Lean.Grind SurfaceRoots
variable {F : Type} [Field F] {x y z : V F}

theorem septic_no_line {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (h₂ : (2:F) ≠ 0)
    (h : ∀ i, (x i)^7+(x i)^2+1 = 0) (hi : ∀ i j, x i = x j → i = j)
    (hc : Constants F) (hy : iso y (sq y)) (hz : iso z (sq z))
    (iy : regular y) (hy₀ : centered y)
    (he : ∀ i j, entry z i j = a*entry x i j + b*entry y i j) :
    ∃ m : F, m ≠ 0 ∧ ∀ i, y i = m*x i :=
  example_no_line ha hb h₂ (test_point h hi) hc hy hz iy hy₀ he

end Septic.SurfaceIsotropic
