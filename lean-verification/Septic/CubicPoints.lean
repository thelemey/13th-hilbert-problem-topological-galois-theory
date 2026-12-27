import Septic.QuarticRoot
import Mathlib.Tactic.LinearCombination

/-! Записка 47. После переноса ветвления на бесконечность
оставшиеся три корня конечны и попарно различны. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R] {M : Type} [Field M] {P Q : Quartic M}
    {a b c d x y : M}
open Polynomial

def dividedCubic (Q : Quartic R) (u v : R) :=
  Q 3*v^2 + (Q 2+Q 3*u)*v + Q 1+Q 2*u+Q 3*u^2

theorem cubic_difference (ht : Q 4 = 0) (u v : M) :
    quarticAt Q v - quarticAt Q u = (v-u)*dividedCubic Q u v := by
  simp [quarticAt,dividedCubic,ht]; ring

theorem cubic_derivative (ht : Q 4 = 0) (u : M) :
    quarticD Q u = dividedCubic Q u u := by simp [quarticD,dividedCubic,ht]; ring

theorem cubic_lead_ne (ht : Q 4 = 0) (hd : jDen Q ≠ 0) : Q 3 ≠ 0 := by
  intro he
  apply hd
  simp [jDen,invariantI,invariantJ,ht,he]
  ring

theorem cubic_split_points [IsAlgClosed M] (ht : Q 4 = 0) (hd : jDen Q ≠ 0) :
    ∃ u v w : M, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      quarticAt Q u = 0 ∧ quarticAt Q v = 0 ∧ quarticAt Q w = 0 := by
  have hn := cubic_lead_ne ht hd
  obtain ⟨u,hu⟩ := quartic_root hd
  let P := C (Q 3) * X^2 + C (Q 2 + Q 3*u) * X + C (Q 1+Q 2*u+Q 3*u^2)
  have he : P.natDegree = 2 := by unfold P; compute_degree!
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_root P (by
    intro h; rw [natDegree_eq_of_degree_eq_some h] at he; contradiction)
  have hv' : dividedCubic Q u v = 0 := by
    simpa [IsRoot,P,dividedCubic,add_assoc] using hv
  let w := -(Q 2+Q 3*u)/Q 3-v
  have hdv (s) : dividedCubic Q u s = Q 3*(s-v)*(s-w) := by
    unfold w
    unfold dividedCubic at hv' ⊢
    field_simp
    linear_combination hv'
  have hf (s) : quarticAt Q s = (s-u)*(Q 3*(s-v)*(s-w)) := by
    rw [← hdv,← cubic_difference ht,hu,sub_zero]
  have hv0 : quarticAt Q v = 0 := by simp [hf]
  have hw0 : quarticAt Q w = 0 := by simp [hf]
  refine ⟨u,v,w,?_,?_,?_,hu,hv0,hw0⟩
  · intro h
    apply quartic_simple hd hu
    rw [cubic_derivative ht,hdv,h]; ring
  · intro h
    apply quartic_simple hd hu
    rw [cubic_derivative ht,hdv,h]; ring
  · intro h
    apply quartic_simple hd hv0
    have hh : Q 3*(v+w) = -(Q 2+Q 3*u) := by
      unfold w
      field_simp
      ring
    rw [← h] at hh
    rw [cubic_derivative ht]
    unfold dividedCubic at hv' ⊢
    linear_combination hv' + (v-u)*hh

end Septic.Diagram
