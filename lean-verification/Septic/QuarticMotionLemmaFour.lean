import Septic.QuarticMotionLineRank
import Septic.QuarticMotionBasePoints
import Septic.QuarticMotionSecond

/-! Записка 62. §4. Лемма 4. Производная J выходит за первое ядро. -/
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

theorem lemma_four : ¬ First D x (U (D a) (D b) (D z)) := by
  let P := quartic u v w
  let B := Motions.normalize x P 0 1
  have hj : values x P 1 ≠ values x P 0 := hy.ne (by decide)
  have hb : B.natDegree = 4 := (normalize_degree hj).trans (quartic_degree ..)
  have hB : ∀ l, D (values x B l) = 0 := by unfold B;rw [normalize_values];exact hs
  have hz : Diagonals D (values x (J a b z)) := fun _ _ hij => base_point hf hx hd hy hs hij
  intro hu
  obtain ⟨r,t,d,hr⟩ := (first_iff hf hx hb hd hB).mp hu
  apply not_stable hf hx (quartic_degree ..) hj hs hz
  refine ⟨r,t,d,fun l => ?_⟩
  have he : D (values x (J a b z) l) = values x (U (D a) (D b) (D z)) l :=
    J_motion (hamilton_roots hx l) D
  rw [he,hr,← normalize_values]
  simp only [values,eval_add,eval_mul,eval_C,B,P]

theorem second_kernel :
    Second D x Q ↔ ∃ r d : M, Q = C r * Motions.normalize x (quartic u v w) 0 1 + C d := by
  have hj : values x (quartic u v w) 1 ≠ values x (quartic u v w) 0 := hy.ne (by decide)
  exact second_iff hf hx ((normalize_degree hj).trans (quartic_degree ..)) hd
    (by rw [normalize_values];exact hs) (lemma_four hf hx hd hy hs)

end Septic.QuarticMotion
