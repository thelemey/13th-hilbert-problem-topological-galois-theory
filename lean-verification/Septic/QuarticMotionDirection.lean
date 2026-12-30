import Septic.QuarticMotionFlat

/-! Записка 62. §1. Одномерность пространства направлений с постоянными отношениями. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}
variable {i j : Label} {a b : M}
variable {Y Z p' : Label → M} {r : constants D →+* Resid V}

variable [CharZero M] {E : Derivation k M M}

theorem only_direction (hf : Family k 7 3 f) (hi : Function.Injective x)
    (hx : ∀ l, eval (x l) f = 0) (hb : B.natDegree = 4) (hd : D ≠ 0)
    (hD : ∀ l, D (values x B l) = 0) (hE : ∀ l, E (values x B l) = 0) :
    ∃ c : M, E = c • D := by
  by_cases hn : E = 0
  · exact ⟨0,by rw [hn,zero_smul]⟩
  obtain ⟨r,hr,h⟩ := lambda hf hi hx hb hd hD
  obtain ⟨s,_,h'⟩ := lambda hf hi hx hb hn hE
  refine ⟨s/r,sub_eq_zero.mp (hf.kernel (P:=B) (by omega) ?_)⟩
  change linearFlow k 7 f B (E - (s/r) • D) = 0
  rw [map_sub,map_smul,show linearFlow k 7 f B E = _ from h',
    show linearFlow k 7 f B D = _ from h,smul_eq_C_mul,← mul_assoc,← map_mul,
    div_mul_cancel₀ _ hr,sub_self]

theorem same_direction (hf : Family k 7 3 (septic a b z)) (hx : RootLabels a b z x)
    (hp : P.natDegree = 4) (hy : values x P 1 ≠ values x P 0) (hd : D ≠ 0)
    (hD : Flat D (values x P)) (hE : Flat E (values x P)) : ∃ c : M, E = c • D := by
  refine only_direction hf hx.inj (hamilton_roots hx) ((normalize_degree hy).trans hp) hd ?_ ?_
  · rw [normalize_values]
    exact hD.ratios 0 1
  rw [normalize_values]
  exact hE.ratios 0 1

end Septic.QuarticMotion
