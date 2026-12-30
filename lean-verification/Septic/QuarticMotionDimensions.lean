import Septic.QuarticMotionSpaces
import Septic.QuarticMotionIndependent
import Septic.QuarticMotionLemmaFour

/-! Записка 62. §5. Точные размерности двух ядер. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}
variable {i j : Label} {a b : M}
variable [CharZero M] [IsAlgClosed k]
variable (hf : Family k 7 3 (septic a b z)) (hx : RootLabels a b z x)
    (hd : D ≠ 0) (hy : Function.Injective (values x (quartic u v w)))
    (hs : ∀ l, D (normed (values x (quartic u v w)) 0 1 l) = 0)
include hf hx hd hy hs

open Module Submodule
omit hy hs [IsAlgClosed k] in
theorem independent_pair (hb : B.natDegree = 4) (hB : ∀ i, D (values x B i) = 0) :
    LinearIndependent M ![centered x B,centered x (J a b z)] := by
  apply linearIndependent_fin2.mpr
  refine ⟨centered_ne x (J_positive ..),?_⟩
  intro t he
  change t • centered x (J a b z) = centered x B at he
  simp only [centered,smul_eq_C_mul] at he
  have hh : C 1 * B + C (-t) * J a b z +
      C (t * eval (x 0) (J a b z) - eval (x 0) B) = 0 := by
    rw [map_one,map_neg,map_sub,map_mul]
    linear_combination -he
  exact one_ne_zero (independent hf hx hb hd hB hh).1

theorem dimensions :
    finrank M (space x (First D x)) = 2 ∧ finrank M (space x (Second D x)) = 1 := by
  let B := Motions.normalize x (quartic u v w) 0 1
  have hj := hy.ne (by decide : (1:Label) ≠ 0)
  have hb : B.natDegree = 4 := (normalize_degree hj).trans (quartic_degree ..)
  have hB : ∀ i, D (values x B i) = 0 := by unfold B;rw [normalize_values];exact hs
  have he : Set.range ![centered x B,centered x (J a b z)] =
      {centered x B,centered x (J a b z)} := by
    ext T
    simp [or_comm]
  constructor
  · rw [space_pair (fun _ => first_iff hf hx hb hd hB),← he,
      finrank_span_eq_card (independent_pair hf hx hd hb hB),Fintype.card_fin]
  rw [space_line (fun _ => second_kernel hf hx hd hy hs)]
  exact finrank_span_singleton (centered_ne x (P:=B) (by omega))

end Septic.QuarticMotion
