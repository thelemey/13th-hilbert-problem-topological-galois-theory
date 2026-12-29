import Septic.PencilParameters
import Septic.MatchTriple

/-! Записка 50. Аффинная карта пространства проекций при скачке ранга на два. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField

def imageAt (t : Label → M) (p q : M) (i : Label) := ((t i)^2-q)/(t i+p)

structure Projection (t z : Label → M) (p q : M) : Prop where
  regular : p^2 ≠ q
  finite : ∀ i, t i+p ≠ 0
  pair : ProjectivePair z (imageAt t p q)

variable {p q : M}

theorem projection_chart
    (hl : QuadMap t z) (hz : Function.Injective z) (ht : ∀ i, t i ∈ D)
    (hd : Algebra.trdeg k D ≤ 1) (hr : 3 ≤ crossRank k z) :
    ∃ p q, Projection t z p q ∧ Transcendental D p ∧ Transcendental D⟮p⟯ q := by
  obtain ⟨a,b,c,d,e,g,hn,he⟩ := hl
  obtain ⟨ha,hp,hq⟩ := (pencil_of_quads hn he).generic ht hd hr hz
  let A := a*e-b*d
  let p := (a*g-c*d)/A
  let q := (b*g-c*e)/A
  have hp' : Transcendental D p := hp
  have hq' : Transcendental D⟮p⟯ q := hq
  have hf (i) : t i+p ≠ 0 := by
    intro hh
    have hu : p ∈ D := (eq_neg_of_add_eq_zero_right hh).symm ▸ D.neg_mem (ht i)
    exact hp' (isAlgebraic_algebraMap (⟨p,hu⟩ : D))
  refine ⟨p,q,⟨?_,hf,?_⟩,hp,hq⟩
  · intro hh
    apply hq'
    rw [← hh]
    exact isAlgebraic_algebraMap (A := M) (⟨p^2,pow_mem (mem_adjoin_simple_self D p) 2⟩ : D⟮p⟯)
  refine ⟨e,-b,-d,a,by rw [neg_mul_neg,mul_comm e];exact ha,fun i => ?_⟩
  have hb : (a*e-b*d)*p = a*g-c*d := mul_div_cancel₀ _ ha
  have hc : (a*e-b*d)*q = b*g-c*e := mul_div_cancel₀ _ ha
  have hh : (t i+p)*imageAt t p q i = t i^2-q := mul_div_cancel₀ _ (hf i)
  apply mul_left_cancel₀ (hn i)
  linear_combination (-d*imageAt t p q i-e)*he i + (a*e-b*d)*hh -
    imageAt t p q i*hb - hc

theorem Projection.defined (h : Projection t z p q)
    (ht : ∀ i, t i ∈ D) (hp : p ∈ D) (hq : q ∈ D) : crossField k z ≤ D := by
  unfold crossField
  rw [← h.pair.normalized_eq]
  refine (crossField_le k (imageAt t p q)).trans (adjoin_le_iff.mpr ?_)
  rintro _ ⟨i,rfl⟩
  exact D.div_mem (D.sub_mem (pow_mem (ht i) 2) hq) (D.add_mem (ht i) hp)

end Septic.Descent
