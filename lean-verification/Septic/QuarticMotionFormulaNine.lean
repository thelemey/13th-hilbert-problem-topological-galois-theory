import Septic.QuarticMotionPlaneSection

/-! Записка 62. §8. Построение данных формулы (9) в выбранной точке столкновения. -/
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

variable [CharZero k] [CharZero M] [CharZero (Resid V)]

set_option maxHeartbeats 800000 in
theorem Limits.formula_nine (h : Limits (algebraMap k (Resid V)) X U W Z t p)
    (hx : RootLabels A B Z' X) (hi : i ≠ j) (ht : t i = t j) (hρ : Preserves D V ρ)
    (hg : Realizes k (values X (quartic U W Z)))
    (hy : Function.Injective (values X (quartic U W Z)))
    (hr : 2 ≤ affRank k (values X (quartic U W Z)) 0 1)
    (hs : ∀ l, D (normed (values X (quartic U W Z)) 0 1 l) = 0) :
    ∃ (σ : outputField k X U W Z →ₐ[k] Resid V) (m n l : Label),
      PlaneSection V A B Z' X U W Z t p σ m n l := by
  let T := outputField k X U W Z
  have he : ρ.comp (algebraMap k (constants D)) = algebraMap k (Resid V) :=
    RingHom.ext fun a => (hρ (algebraMap k (constants D) a)).unique (h.base a)
  have h' : Limits (ρ.comp (algebraMap k (constants D))) X U W Z t p := he.symm ▸ h
  obtain ⟨f,hm,hu,_⟩ := h'.output_residues hx hρ hy hs
  let g : T →ₐ[k] Resid V :=
    { f with commutes' := fun a => (hm (algebraMap k T a)).unique (h.base a) }
  obtain ⟨c,d,e,he',hy',hj,hb,hd,hp⟩ := h.projected_jet hx hi ht hρ g hm hg hy hr hs
  exact ⟨g,plane_section (σ':=g) h hx hm hu he' hy' hj hb hd hp⟩

end Septic.QuarticMotion
