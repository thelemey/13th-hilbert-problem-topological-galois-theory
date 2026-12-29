import Septic.MatchUnique
import Septic.FreeCross

/-! Записка 50. Совмещение четырёх меток даёт одно общее двойное отношение. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
open Quarter

theorem cross_on {f : Frame M} {i j l r : Label}
    (hi : Matches f (t i) (u i)) (hj : Matches f (t j) (u j))
    (hl : Matches f (t l) (u l)) (hr : Matches f (t r) (u r)) :
    cross u i j l r = cross t i j l r := by
  let d a := f.c*t a+f.e
  have he (a b) (ha : Matches f (t a) (u a)) (hb : Matches f (t b) (u b)) :
      d a*d b*(u a-u b) = (f.a*f.e-f.b*f.c)*(t a-t b) := by
    unfold d
    unfold Matches at ha hb
    linear_combination (f.c*t b+f.e)*ha - (f.c*t a+f.e)*hb
  have hn : d i*d j*(d l*d r) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hi.finite hj.finite) (mul_ne_zero hl.finite hr.finite)
  unfold cross
  rw [← mul_div_mul_left _ _ hn,← mul_div_mul_left ((t i-t j)*(t l-t r)) _ (mul_ne_zero f.det f.det)]
  congr 1
  · rw [mul_mul_mul_comm,he _ _ hi hj,he _ _ hl hr,mul_mul_mul_comm (f.a*f.e-f.b*f.c)]
  · rw [show d i*d j*(d l*d r) = d i*d r*(d l*d j) by ring,
      mul_mul_mul_comm,he _ _ hi hr,he _ _ hl hj,mul_mul_mul_comm (f.a*f.e-f.b*f.c)]

theorem cross_in (ht : ∀ i, t i ∈ D) (i j l r) : cross t i j l r ∈ D :=
  D.div_mem (D.mul_mem (D.sub_mem (ht i) (ht j)) (D.sub_mem (ht l) (ht r)))
    (D.mul_mem (D.sub_mem (ht i) (ht r)) (D.sub_mem (ht l) (ht j)))

theorem common_cross (h : FreeCross k t) (ht : ∀ i, t i ∈ D)
    {E : IntermediateField k M} (hu : ∀ i, u i ∈ E)
    {f : Frame M} (hs : 4 ≤ (matched f t u).card) :
    ∃ p ∈ D, p ∈ E ∧ Transcendental k p := by
  obtain ⟨s,hsub,hc⟩ := exists_subset_card_eq hs
  obtain ⟨i,j,l,r,h₁,h₂,h₃,h₄,h₅,h₆,rfl⟩ := card_eq_four.mp hc
  refine ⟨_,cross_in ht i j l r,?_,h _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆⟩
  have hm (n) (hn : n ∈ ({i,j,l,r} : Finset Label)) := mem_matched.mp (hsub hn)
  rw [← cross_on (hm i (by simp)) (hm j (by simp)) (hm l (by simp)) (hm r (by simp))]
  exact cross_in hu i j l r

end Septic.Descent
