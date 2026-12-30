import Septic.MotionsLinearGenerator
import Septic.MotionsPowerGenerator

/-! Записка 61. §4. Полная классификация образующих, их слоёв над нулём и бесконечностью аргумента и обратная нормировка. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}

theorem two_fibers {a b c d : Ω} (h : a*d-b*c ≠ 0) {e : ℕ} (he : 0 < e)
    (s r : Ω) :
    let A := a*s^e + b*r^e
    let B := c*s^e + d*r^e
    (A*d = B*b ↔ s = 0) ∧ (A*c = B*a ↔ r = 0) := by
  intro A B
  have h₁ : A*d - B*b = (a*d-b*c) * s^e := by unfold A B;ring
  have h₂ : B*a - A*c = (a*d-b*c) * r^e := by unfold A B;ring
  rw [← sub_eq_zero,h₁,eq_comm (a:=A*c),← sub_eq_zero (a:=B*a),h₂]
  simp only [mul_eq_zero,h,false_or,pow_eq_zero_iff he.ne',and_self]

theorem inverse_output {a b c d : Ω} (h : a*d-b*c ≠ 0)
    (hn : c*z+d ≠ 0) (ht : t = (a*z+b)/(c*z+d)) :
    a-c*t ≠ 0 ∧ (d*t-b)/(a-c*t) = z := by
  have he := (eq_div_iff hn).mp ht
  have hh : a-c*t ≠ 0 := by
    intro hz
    apply h
    linear_combination (c*z+d)*hz + c*he
  refine ⟨hh,(div_eq_iff hh).mpr ?_⟩
  linear_combination he

theorem classify_generator [CharZero M] [IsAlgClosed Ω] (hz : Transcendental M z)
    (hp : 0 < P.natDegree) (hq : 0 < Q.natDegree) (hg : M⟮t⟯ = M⟮aeval z P, aeval z⁻¹ Q⟯) :
    let e := commonExp P Q
    ∃ a b c d : M, a*d - b*c ≠ 0 ∧
      let A := algebraMap M Ω a
      let B := algebraMap M Ω b
      let C := algebraMap M Ω c
      let D := algebraMap M Ω d
      C*z^e+D ≠ 0 ∧ t = (A*z^e+B)/(C*z^e+D) ∧
      (A-C*t ≠ 0 ∧ (D*t-B)/(A-C*t) = z^e) ∧
      ∀ s r : Ω, let p := A*s^e+B*r^e; let q := C*s^e+D*r^e
        (p*D = q*B ↔ s = 0) ∧ (p*C = q*A ↔ r = 0) := by
  intro e
  have he := common_pos hp Q
  have hv := generic_value hz (P:=X^e) (by rw [natDegree_X_pow];exact he)
  rw [map_pow,aeval_X] at hv
  obtain ⟨a,b,c,d,hd,hn,ht⟩ := generator_linear hv (hg.trans (power_generator hz hp hq))
  have hh : algebraMap M Ω a * algebraMap M Ω d - algebraMap M Ω b * algebraMap M Ω c ≠ 0 := by
    rw [← map_mul,← map_mul,← map_sub]
    exact (_root_.map_ne_zero _).mpr hd
  exact ⟨a,b,c,d,hd,hn,ht,inverse_output hh hn ht,two_fibers hh he⟩

end Septic.Motions
