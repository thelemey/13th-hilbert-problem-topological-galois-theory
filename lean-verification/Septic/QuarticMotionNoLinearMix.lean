import Septic.QuarticMotionLinearMix
import Septic.QuarticMotionCorollarySix

/-! Записка 62. §7. Исключение аффинно-линейного смешивания с обратимой предельной матрицей. -/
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

theorem Limits.no_linear_mix (h : Limits (ρ.comp (algebraMap k (constants D))) X U W Z t p)
    (s : Setting E A B Z' X) (hU : U ∈ E) (hW : W ∈ E) (hZ : Z ∈ E)
    (hr : affRank k (values X (quartic U W Z)) 0 1 ≤ 2)
    (hi : i ≠ j) (ht : t i = t j) (hρ : Preserves D V ρ)
    (hs : ∀ l, D (normed (values X (quartic U W Z)) 0 1 l) = 0)
    (hF : Algebra.trdeg k F ≤ 2)
    {T : Matrix (Fin 3) (Fin 3) M} {b g : Fin 3 → M}
    (hT : ∀ l m, RegularMix V F ![A,B,Z',delta X] (T l m))
    (hb : ∀ l, RegularMix V F ![A,B,Z',delta X] (b l))
    (hd : Reduces V T.det u) (hu : u ≠ 0) (hh : ∀ l, g l ∈ F) :
    ![U,W,Z] ≠ T.mulVec g + b := by
  intro he
  letI : CharZero (Resid V) := residue_charZero ρ
  letI : Algebra k (Resid V) := (ρ.comp (algebraMap k (constants D))).toAlgebra
  obtain ⟨hg,hy⟩ := s.outputs hU hW hZ
  obtain ⟨c,b',hl,hj,hc⟩ := h.mixing_data s.labels hi ht hρ hg hy
    (s.rank_two hU hW hZ hr).1.ge hs
  exact hF.not_gt (affine_rank h.base (hc F) hT hd hu hb hh hj hl he)

end Septic.QuarticMotion
