import Septic.QuarticMotionMixBase
import Septic.QuarticMotionMixRank
import Septic.QuarticMotionOriginal
import Septic.QuarticMotionMarkedLimit

/-! Записка 62. §7. Запрет регулярного смешивания с базой в каждом месте из §3. -/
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
variable {F E : IntermediateField k M}
variable [CharZero k] [CharZero M]

theorem Limits.corollary_six (h : Limits (ρ.comp (algebraMap k (constants D))) X U W Z t p)
    (s : Setting E A B Z' X) (hU : U ∈ E) (hW : W ∈ E) (hZ : Z ∈ E)
    (hr : affRank k (values X (quartic U W Z)) 0 1 ≤ 2)
    (hi : i ≠ j) (ht : t i = t j) (hρ : Preserves D V ρ)
    (hs : ∀ l, D (normed (values X (quartic U W Z)) 0 1 l) = 0)
    (hF : Algebra.trdeg k F ≤ 2) :
    ¬ ∀ l, RegularMix V F ![A,B,Z',delta X] (![U,W,Z] l) := by
  intro hm
  letI : CharZero (Resid V) := residue_charZero ρ
  letI : Algebra k (Resid V) := (ρ.comp (algebraMap k (constants D))).toAlgebra
  obtain ⟨hg,hy⟩ := s.outputs hU hW hZ
  obtain ⟨c,b,hu,hb,hc⟩ := h.mixing_data s.labels hi ht hρ hg hy
    (s.rank_two hU hW hZ hr).1.ge hs
  exact hF.not_gt (mix_rank h.base (fun l => (hm l).mem (hc F)) hb hu)

theorem Setting.bad_place [IsAlgClosed k]
    (s : Setting E A B Z' X) (hU : U ∈ E) (hW : W ∈ E) (hZ : Z ∈ E)
    (hr : affRank k (values X (quartic U W Z)) 0 1 ≤ 2) (hi : i ≠ j) :
    ∃ (V : ValuationSubring M) (r : k →+* Resid V) (t : Label → k) (p : Fin 3 → k),
      t i = t j ∧ Limits r X U W Z t p ∧
        ∀ F : IntermediateField k M, Algebra.trdeg k F ≤ 2 →
          ¬ ∀ l, RegularMix V F ![A,B,Z',delta X] (![U,W,Z] l) := by
  obtain ⟨_,D,hd,hs⟩ := s.rank_two hU hW hZ hr
  obtain ⟨V,ρ,t,p,hρ,ht,h⟩ := marked_limit s.family s.labels hd (s.outputs hU hW hZ).2 hs hi
  exact ⟨V,_,t,p,ht,h,fun _ => h.corollary_six s hU hW hZ hr hi ht hρ hs⟩

end Septic.QuarticMotion
