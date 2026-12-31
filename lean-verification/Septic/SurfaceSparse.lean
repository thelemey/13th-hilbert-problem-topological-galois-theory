import Septic.SurfaceNewton
import Septic.SurfaceNoLine

/-! Записка 23, §§6–7. Суммы разделённых разностей и их первых
двух производных для F(T)=T⁷+aT²+bT+c. -/
namespace Septic.SurfaceRoots
open Lean.Grind SurfaceCubics
variable {F : Type} [Field F] {x : Fin 7 → F} {a b c : F}

def sparseJet (a b c r : F) : Jet F :=
  ⟨sparse a b c r,7*r^6+2*a*r+b,42*r^5+2*a,210*r^4⟩

def firstDiff (a t r : F) := 6*t^5+5*t^4*r+4*t^3*r^2+3*t^2*r^3+2*t*r^4+r^5+a
def secondDiff (t r : F) := 30*t^4+20*t^3*r+12*t^2*r^2+6*t*r^3+2*r^4

theorem trace_differences (h : ∀ i, sparse a b c (x i) = 0)
    (hi : ∀ i j, x i = x j → i = j) (r : F) :
    tr x (difference a b r) = (sparseJet a b c r).d ∧
    tr x (firstDiff a r) = (sparseJet a b c r).e ∧
    tr x (secondDiff r) = (sparseJet a b c r).f := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := sparse_sums h hi
  simp only [sparseJet]
  refine ⟨?_,?_,?_⟩
  · rw [row,h₁,h₂,h₃,h₄,h₅,h₆]
    grind
  · calc
      _ = 42*r^5+5*r^4*tr x (fun t => t)+4*r^3*tr x (fun t => t^2)+
          3*r^2*tr x (fun t => t^3)+2*r*tr x (fun t => t^4)+
          tr x (fun t => t^5)+7*a := by unfold tr firstDiff; grind
      _ = _ := by rw [h₁,h₂,h₃,h₄,h₅]; grind
  · calc
      _ = 210*r^4+20*r^3*tr x (fun t => t)+12*r^2*tr x (fun t => t^2)+
          6*r*tr x (fun t => t^3)+2*tr x (fun t => t^4) := by unfold tr secondDiff; grind
      _ = _ := by rw [h₁,h₂,h₃,h₄]; grind

theorem weight_aux (A B C P D E l z w : F)
    (hp : l*A = P) (hd : A+l*B = D) (he : 2*B+l*C = E) (hw : l*z = w) :
    w*A = z*P ∧ w^2*B = w*D*z-P*z^2 ∧ w^3*C = w^2*E*z-2*w*D*z^2+2*P*z^3 := by
  rw [← hw,← hp,← hd,← he]
  exact ⟨by grind,by grind,by grind⟩

theorem weighted (r t z w : F) (hr : sparse a b c t = 0) (hw : (r-t)*z = w) :
    let J := sparseJet a b c r
    w*difference a b r t = z*J.val ∧
    w^2*firstDiff a r t = w*J.d*z-J.val*z^2 ∧
    w^3*secondDiff r t = w^2*J.e*z-2*w*J.d*z^2+2*J.val*z^3 := by
  simp only [sparseJet]
  apply weight_aux _ _ _ _ _ _ _ _ _ _ _ _ hw
  · unfold sparse at hr ⊢
    unfold difference
    grind
  · unfold difference firstDiff
    grind
  · unfold firstDiff secondDiff
    grind

def total (v : Fin 7 → F) := v 0+v 1+v 2+v 3+v 4+v 5+v 6

theorem sum_identity (A : F → F) (x z : Fin 7 → F) (w d e f : F)
    (h : ∀ i, w*A (x i) = d*z i+e*(z i)^2+f*(z i)^3) :
    w*tr x A = d*moment z 1 labels + e*moment z 2 labels + f*moment z 3 labels := by
  calc
    _ = total (fun i => w*A (x i)) := by unfold tr total; grind
    _ = total (fun i => d*z i+e*(z i)^2+f*(z i)^3) := congrArg total (funext h)
    _ = _ := by simp only [total,moment,labels]; grind

theorem jet_at_pole (h : ∀ i, sparse a b c (x i) = 0)
    (hi : ∀ i j, x i = x j → i = j) (z : Fin 7 → F) (r w : F)
    (hw : ∀ i, (r-x i)*z i = w) :
    identities (sparseJet a b c r) w (moment z 1 labels) (moment z 2 labels) (moment z 3 labels) := by
  let J := sparseJet a b c r
  have H (i) := weighted r _ _ _ (h i) (hw i)
  obtain ⟨h₁,h₂,h₃⟩ := trace_differences h hi r
  have P := sum_identity (difference a b r) x z w J.val 0 0
    (fun i => by have ht := (H i).1; change w*difference a b r (x i) = z i*J.val at ht; rw [ht]; grind)
  have D := sum_identity (firstDiff a r) x z (w^2) (w*J.d) (-J.val) 0
    (fun i => by rw [(H i).2.1]; unfold J; grind)
  have E := sum_identity (secondDiff r) x z (w^3) (w^2*J.e) (-2*w*J.d) (2*J.val)
    (fun i => by rw [(H i).2.2]; unfold J; grind)
  rw [h₁] at P
  rw [h₂] at D
  rw [h₃] at E
  change w*J.d = _ at P
  change w^2*J.e = _ at D
  change w^3*J.f = _ at E
  change identities J _ _ _ _
  rw [show -2*w*J.d = -2*(w*J.d) by grind,P] at E
  rw [P] at D
  rw [D] at E
  unfold identities
  exact ⟨by rw [P]; grind,by rw [D]; grind,by rw [E]; grind⟩

end Septic.SurfaceRoots
