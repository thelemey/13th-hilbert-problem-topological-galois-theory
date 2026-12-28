import Septic.BranchProduct
import Septic.CriticalExpansion

/-! Записка 48, §3. Вычисляем j через параметр d. Аргумент
остаётся верным при корне исходного дискриминанта на бесконечности. -/
namespace Septic.Diagram
variable {M : Type} [Field M] {P Q : Row M} {u v s d : M}

def evenForm (d : M) : Quartic M := ![1,0,-(d+1),0,d]

theorem even_binary (d x y : M) :
    binaryQ (evenForm d) x y = (y^2-x^2)*(y^2-d*x^2) := by
  simp [binaryQ,evenForm]
  ring

structure SquareCoordinates (P Q : Row M) (u v s d : M) : Prop where
  num : PencilRelation P u v
  den : PencilRelation Q u v
  distinct : u ≠ v
  scale : s ≠ 0
  a : quad P u ≠ 0
  c : quad Q u ≠ 0
  first : quad P v = -quad P u*s^2
  second : quad Q v = -quad Q u*d*s^2

namespace SquareCoordinates
variable (h : SquareCoordinates P Q u v s d)
include h

theorem det : s*(-v)-(-s*u)*1 ≠ 0 := by
  rw [show s*(-v)-(-s*u)*1 = s*(u-v) by ring]
  exact mul_ne_zero h.scale (sub_ne_zero.mpr h.distinct)

theorem top (w : M) : (u-v)^2 * quad P w =
    quad P u*((w-v)^2-(s*(w-u))^2) := by
  rw [h.num.value,h.first];ring

theorem bottom (w : M) : (u-v)^2 * quad Q w =
    quad Q u*((w-v)^2-d*(s*(w-u))^2) := by
  rw [h.den.value,h.second];ring

theorem j [CharZero M] {R : Quartic M} {r : M} (hr : r ≠ 0)
    (he : ∀ w, quarticAt R w = r*(quad P w*quad Q w)) :
    jInvariant R = jInvariant (evenForm d) := by
  obtain ⟨S,hS⟩ := changes_projective (evenForm d) h.det
  have hn := pow_ne_zero 4 (sub_ne_zero.mpr h.distinct)
  have hf (w) : quarticAt R w = r*(quad P u*quad Q u)/(u-v)^4 * quarticAt S w := by
    rw [he,← binary_affine,hS.value,even_binary,div_mul_eq_mul_div,eq_div_iff hn]
    rw [show s*w+-s*u*1=s*(w-u) by ring,show 1*w+-v*1=w-v by ring,
      show r*(quad P w*quad Q w)*(u-v)^4 =
        r*(((u-v)^2*quad P w)*((u-v)^2*quad Q w)) by ring,h.top,h.bottom]
    ring
  exact (scalar_invariants (div_ne_zero (mul_ne_zero hr (mul_ne_zero h.a h.c)) hn)
    (quartic_scalar_of_values hf) 0 0).1.trans (hS.j h.det)

end SquareCoordinates

theorem even_nonconstant {k : Type} [Field k] [Algebra k M]
    (h : Transcendental k (jInvariant (evenForm d))) :
    d ∉ Set.range (algebraMap k M) := by
  rintro ⟨e,rfl⟩
  apply h
  have he : jInvariant (evenForm (algebraMap k M e)) =
      algebraMap k M (jInvariant (evenForm e)) := by
    simp [jInvariant,jDen,invariantI,invariantJ,evenForm,map_ofNat]
  rw [he]
  exact isAlgebraic_algebraMap _

end Septic.Diagram
