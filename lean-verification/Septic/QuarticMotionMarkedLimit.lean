import Septic.QuarticMotionLimitsOverBase

/-! Записка 62. §3. Согласованный выбор предельных данных для выделенной пары. -/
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

variable [IsAlgClosed k] [CharZero M]

theorem marked_limit (hf : Family k 7 3 (septic A B Z')) (hx : RootLabels A B Z' X)
    (hd : D ≠ 0) (hy : Function.Injective (values X (quartic U W Z)))
    (hs : ∀ l, D (normed (values X (quartic U W Z)) 0 1 l) = 0) (hi : i ≠ j) :
    ∃ (V : ValuationSubring M) (ρ : constants D →+* Resid V) (t : Label → k) (p : Fin 3 → k),
      Preserves D V ρ ∧ t i = t j ∧
        Limits (ρ.comp (algebraMap k (constants D))) X U W Z t p := by
  obtain ⟨V,ρ,q,hρ,hq,he,hH,hp,hc,hn,α,β,γ,hU,hW,hZ,h⟩ :=
    every_pair hf hx hd hy hs hi
  letI : CharZero (Resid V) := residue_charZero ρ
  let r := ρ.comp (algebraMap k (constants D))
  have hr : OverBase V r := fun a => hρ (algebraMap k (constants D) a)
  obtain ⟨t,p,hl,ht⟩ := data_over_base hr hq hH hp hc hn hU hW hZ h
  rw [← ht] at he
  exact ⟨V,ρ,t,p,hρ,r.injective he,hl⟩

end Septic.QuarticMotion
