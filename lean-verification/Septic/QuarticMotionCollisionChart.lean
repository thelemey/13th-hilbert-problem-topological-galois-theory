import Septic.QuarticMotionKummerChart
import Septic.QuarticMotionFractionOrder

/-! Записка 62. §9. Совпадение исходного места в формальных координатах с исключительным порядком теоремы 7. -/
namespace Septic.QuarticMotion
open IntermediateField Module Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {E : IntermediateField k M}
    {a b z u v w : M} {x : Label → M}
open Finset
variable {i j : Label}

def KummerAtPair (L : IntermediateField k M) (x : Label → M) (i j : Label) : Prop :=
  ∀ e : Algebra.adjoin k (Set.range x) →ₐ[k] k,
    let t := e ∘ affineLabel k x
    t i = t j → (univ.image t).card = 4 → KummerChart L e

theorem Exceptional.kummer {V : ValuationSubring M} {t : Label → k} {l : Label}
    (h : Exceptional V x t l) (hx : RootLabels a b z x)
    (hp : Parameter V ((septicField k a b z x).restrictScalars k) (increment x t l))
    (ht : t i = t j) (hf : (univ.image t).card = 4)
    (hs : KummerAtPair ((septicField k a b z x).restrictScalars k) x i j) :
    RationalSplitting k ((septicField k a b z x).restrictScalars k) V := by
  obtain ⟨e,he,hu⟩ := h.fractions hp hx
  have hh := hs e (by rw [he]; exact ht) (by rw [he]; exact hf)
  apply hh.split
  · intro f
    rw [marked_field k hx]
    apply algebra_adjoin_le_adjoin
    exact f.property
  intro c hc hn
  obtain ⟨f,g,p,q,_,he',hf',hg',_,hd⟩ := hu c hc hn
  exact ⟨f,g,p,q,he',hf',hg',hd⟩

end Septic.QuarticMotion
