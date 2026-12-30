import Septic.QuarticMotionMultiplicity
import Septic.QuarticMotionExceptionalOrder

/-! Записка 62. §8. Формула исключительного порядка для всего поля размеченных корней. -/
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

theorem Exceptional.fractions (h : Exceptional V X t i)
    (hp : Parameter V ((septicField k A B Z' X).restrictScalars k) (increment X t i))
    (hx : RootLabels A B Z' X) :
    let R := Algebra.adjoin k (Set.range X)
    let L := (septicField k A B Z' X).restrictScalars k
    ∃ e : R →ₐ[k] k, e ∘ affineLabel k X = t ∧
      ∀ a ∈ L, a ≠ 0 → ∃ (f g : R) (n m : ℕ) (u : Resid V),
        a = (f:M) / g ∧ MultiplicityAt e f n ∧ MultiplicityAt e g m ∧
        InitialForm (RingHom.id (Resid V)) (increment X t i) a ((n:ℤ)-m) u ∧
        (a ∈ V ↔ m ≤ n) := by
  intro R L
  obtain ⟨e,he,ht⟩ := h
  have heq : L = labelField k X := marked_field k hx
  have hm (a : R) : (a : M) ∈ L := by
    rw [heq]
    apply algebra_adjoin_le_adjoin
    exact a.property
  refine ⟨e,he,?_⟩
  intro a ha hn
  rw [heq] at ha
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_adjoin_iff_div.mp ha
  let f : R := ⟨b,hb⟩
  let g : R := ⟨c,hc⟩
  have hf : f ≠ 0 := by
    intro hz
    have hu : b = 0 := congrArg Subtype.val hz
    exact hn (by rw [hu,zero_div])
  have hg : g ≠ 0 := by
    intro hz
    have hu : c = 0 := congrArg Subtype.val hz
    exact hn (by rw [hu,div_zero])
  obtain ⟨n,m,u,hh⟩ := hp.fraction ht hm hf hg
  exact ⟨f,g,n,m,u,rfl,hh⟩

end Septic.QuarticMotion
