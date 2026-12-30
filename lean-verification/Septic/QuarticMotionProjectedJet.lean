import Septic.QuarticMotionProjectionNine
import Septic.QuarticMotionOutputField
import Septic.QuarticMotionGeneralJets

/-! Записка 62. §8. Проекция нормированных значений даёт общее направление приращений. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {X : Label → M} {t : Label → k} {d : Label → Resid V}
variable {U W Z : M} {p : Fin 3 → k} {i j : Label}
open Polynomial Motions
variable {b' : Fin 3 → Resid V} {A B Z' : M} {D : Derivation k M M}
    {ρ : constants D →+* Resid V}
open IntermediateField
variable {F : IntermediateField k M} {σ : F →+* Resid V}
variable {l : Label} [Algebra k (Resid V)]

noncomputable def outputEntry (k : Type) [Field k] [Algebra k M] (X : Label → M)
    (U W Z : M) (l : Label) : outputField k X U W Z :=
  ⟨normed (values X (quartic U W Z)) 0 1 l,subset_adjoin k _ (Set.mem_range_self l)⟩

noncomputable def projected (r : k →+* Resid V) (t : Label → k) (p : Fin 3 → k)
    (σ : outputField k X U W Z →+* Resid V) :=
  projectNine (r ∘ t) (quartic (r (p 0)) (r (p 1)) (r (p 2))) (σ ∘ outputEntry k X U W Z)

variable [CharZero k] [CharZero M] [CharZero (Resid V)]

set_option maxHeartbeats 600000 in
theorem Limits.projected_jet (h : Limits (algebraMap k (Resid V)) X U W Z t p)
    (hx : RootLabels A B Z' X) (hi : i ≠ j) (ht : t i = t j) (hρ : Preserves D V ρ)
    (σ : outputField k X U W Z →ₐ[k] Resid V)
    (hσ : ∀ a : outputField k X U W Z, Reduces V (a : M) (σ a))
    (hg : Realizes k (values X (quartic U W Z)))
    (hy : Function.Injective (values X (quartic U W Z)))
    (hr : 2 ≤ affRank k (values X (quartic U W Z)) 0 1)
    (hs : ∀ l, D (normed (values X (quartic U W Z)) 0 1 l) = 0) :
    let r := algebraMap k (Resid V)
    let y := values X (quartic U W Z)
    ∃ (c : M) (d : Label → Resid V) (e : Resid V),
      e ≠ 0 ∧ Reduces V (c * (y 1 - y 0)) e ∧ (∀ l, Jet r c (X l) (t l) (d l)) ∧
      BlockSums (r ∘ t) d ∧ Big k d ∧ d = e • projected r t p σ.toRingHom := by
  intro r y
  obtain ⟨c,d,b,e,_,he,hred,hx',_,hd,_,_,_,_,hl⟩ := h.contact hx hi ht hρ hy hs
  have hh (l : Label) : outputSlope r t p d b l - outputSlope r t p d b 0 =
      e * σ (outputEntry k X U W Z l) := by
    exact (hl l).trans (congrArg (e * ·) ((hρ ⟨_,hs l⟩).unique (hσ (outputEntry k X U W Z l))))
  have hb := block_specialization hg hy hr σ (a:=outputEntry k X U W Z)
    (z:=outputSlope r t p d b) rfl he hh h.four
  refine ⟨c,d,e,he,hred,hx',hd,?_,?_⟩
  · exact (big_response (a:=p 0) (b:=p 1) (c:=p 2) (p:=b) hd rfl hb).2
  exact projection_nine (p:=b) hd h.equation hh

end Septic.QuarticMotion
