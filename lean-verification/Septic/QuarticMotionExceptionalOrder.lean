import Septic.QuarticMotionInputSpans
import Septic.QuarticMotionIdealOrder
import Septic.QuarticMotionIdealFirst
import Septic.QuarticMotionPlaneSection

/-! Записка 62. §8. Порядок вдоль исключительной плоскости на размеченных корнях. -/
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
variable {f : Algebra.adjoin k (Set.range X) →ₐ[k] k}

def Exceptional (V : ValuationSubring M) (X : Label → M) (t : Label → k) (i : Label) :=
  ∃ e : Algebra.adjoin k (Set.range X) →ₐ[k] k, e ∘ affineLabel k X = t ∧
    ∀ a : Algebra.adjoin k (Set.range X), ∀ n : ℕ,
      a ∈ RingHom.ker e ^ n ↔ (a : M) / (increment X t i)^n ∈ V

variable [CharZero k] [CharZero M] [CharZero (Resid V)]
    {σ' : outputField k X U W Z →ₐ[k] Resid V}

set_option maxHeartbeats 1000000 in
theorem PlaneSection.exceptional (H : PlaneSection V A B Z' X U W Z t p σ' i j l)
    (hx : RootLabels A B Z' X) (h : Limits (algebraMap k (Resid V)) X U W Z t p) :
    Exceptional V X t i := by
  let R := Algebra.adjoin k (Set.range X)
  let r := algebraMap k (Resid V)
  let d := projected r t p σ'.toRingHom
  have hr : ∀ a ∈ Set.range X, ∃ b, Reduces V a (r b) := by
    rintro _ ⟨m,rfl⟩
    exact ⟨_,h.inputs m⟩
  obtain ⟨e,he⟩ := point_specialization h.base hr
  have ht : e ∘ affineLabel k X = t :=
    funext fun m => r.injective ((he (affineLabel k X m)).unique (h.inputs m))
  have hb : BlockSums (r ∘ t) d := by
    let P := quartic (r (p 0)) (r (p 1)) (r (p 2))
    let y := σ'.toRingHom ∘ outputEntry k X U W Z
    have hu := (inner_balanced (r ∘ t) y).multiply (fun a => (eval a (derivative P))⁻¹)
    simp only [d,projected,projectNine,LinearMap.coe_mk,AddHom.coe_mk,div_eq_mul_inv]
    exact hu
  have hs := input_spans hx ht h.four hb H.nonzero H.general H.input.nonzero
  have hp (m : Fin 2) : Reduces V (twoRatios (increment X t) i j l m) (twoRatios d i j l m) := by
    fin_cases m
    · exact H.ratios j
    exact H.ratios l
  obtain ⟨g,hg,_⟩ := rational_map h.base hp H.general
  have ha (a : R) : (a : M) ∈ V := reduces_mem (he a)
  refine ⟨e,ht,hs.order (σ:=g.toRingHom) H.input.nonzero H.input.centered hg ha
    (first_quotient ha ?_)⟩
  rintro a ⟨m,hm⟩
  have he' : e a = t m := by
    rw [show a = affineLabel k X m from Subtype.ext hm.symm]
    exact congrFun ht m
  rw [he',← hm]
  exact reduces_mem (H.ratios m)

end Septic.QuarticMotion
