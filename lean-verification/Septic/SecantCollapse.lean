import Septic.BinaryArrows
import Septic.PencilParameters

/-! Записка 50. Общая проекция не отождествляет две различные рациональные точки источника. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
open Quarter

variable {a b c d e g x y v A B C : M}

theorem secant_identity
    (hu : (d*v^2+e*v+g)*z i = a*v^2+b*v+c)
    (hg : binary d e g x y*z i = binary a b c x y) :
    (y*v-x)*((a*e-b*d)*x*v+(a*g-c*d)*(x+y*v)+(b*g-c*e)*y) = 0 := by
  unfold binary at hg
  linear_combination (d*v^2+e*v+g)*hg - (d*x^2+e*x*y+g*y^2)*hu

theorem no_secant (hx : x ∈ D) (hy : y ∈ D) (hv : v ∈ D)
    (ha : A ≠ 0) (hb : Transcendental D (B/A)) (hc : Transcendental D⟮B/A⟯ (C/A))
    (he : (y*v-x)*(A*x*v+B*(x+y*v)+C*y) = 0) : y*v = x := by
  by_contra hn
  have hh := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)
  by_cases hz : y = 0
  · have hx' : x ≠ 0 := fun h => hn (by rw [hz,zero_mul,h])
    have hv' : B/A = -v := by
      rw [div_eq_iff ha]
      apply mul_left_cancel₀ hx'
      rw [hz] at hh
      linear_combination hh
    apply hb
    rw [hv']
    exact isAlgebraic_algebraMap (⟨_,D.neg_mem hv⟩ : D)
  let T := D⟮B/A⟯
  have ht (w : M) (hw : w ∈ D) : w ∈ T := T.algebraMap_mem (⟨w,hw⟩ : D)
  have he' : C/A = -(x*v+(B/A)*(x+y*v))/y := by
    field_simp
    linear_combination hh
  apply hc
  rw [he']
  exact isAlgebraic_algebraMap (⟨_,T.div_mem (T.neg_mem (T.add_mem (ht _ (D.mul_mem hx hv))
    (T.mul_mem (mem_adjoin_simple_self D _) (ht _ (D.add_mem hx (D.mul_mem hy hv))))))
      (ht y hy)⟩ : T)

theorem matched_all (ht : Function.Injective t) (hz : Function.Injective z)
    (hl : QuadMap t z) (hr : QuadMap u z)
    (ht' : ∀ i, t i ∈ D) (hu' : ∀ i, u i ∈ D)
    (hd : Algebra.trdeg k D ≤ 1) (hx : 3 ≤ crossRank k z)
    {f : Frame M} (hs : 5 ≤ (matched f t u).card)
    (hf : f.a ∈ D ∧ f.b ∈ D ∧ f.c ∈ D ∧ f.e ∈ D) : ProjectivePair t u := by
  obtain ⟨a,b,c,d,e,g,hn,he⟩ := hr
  obtain ⟨ha,hb,hc⟩ := (pencil_of_quads hn he).generic hu' hd hx hz
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hf
  refine ⟨_,_,_,_,f.det,fun i => ?_⟩
  exact no_secant (D.add_mem (D.mul_mem h₁ (ht' i)) h₂) (D.add_mem (D.mul_mem h₃ (ht' i)) h₄)
    (hu' i) ha hb hc (secant_identity (he i) (extend_arrow ht hs hl he i))

end Septic.Descent
