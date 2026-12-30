import Septic.MotionsBoundary
import Septic.MotionsLogarithmic
import Septic.MotionsHamilton

/-! Записка 61. §5. Единственное направление по заданному частному, включая случаи степеней 4 и 5. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
variable {i j : Fin n} {y : Fin n → M}
variable [CharZero M]

theorem Family.boundary (h : Family k n m f) (hi : Function.Injective x)
    (hx : ∀ i, eval (x i) f = 0) (hp : 0 < P.natDegree) (hl : P.natDegree < n)
    (hg : n ≤ m+P.natDegree) (hr : rank k (values x P) = n-1-P.natDegree) :
    (∀ w, (critical n f).IsRoot w → eval w (derivative P) ≠ 0) ∧
    ∀ Q : M[X], Q.natDegree ≤ m+P.natDegree-n →
      ∃! D : directions k (values x P), flow D.val n f P = f * Q ∧
        ∀ w, (critical n f).IsRoot w →
          D.val (target n f w) / target n f w = -(eval w Q) / (w * eval w (derivative P)) := by
  have he : rank k (values x P) = min m (n-1-P.natDegree) := by omega
  obtain ⟨D,hD,_⟩ := h.prescribe hi hx hp he hl (Q:=1) (by rw [natDegree_one];omega)
  have ht (w) (hw : (critical n f).IsRoot w) : eval w (derivative P) ≠ 0 :=
    h.regular_at_critical hD hw (by simp)
  refine ⟨ht,?_⟩
  intro Q hQ
  obtain ⟨E,hE,hu⟩ := h.prescribe hi hx hp he hl (Q:=Q) (by omega)
  exact ⟨E,⟨hE,fun w hw => h.log_speed hE hw (ht w hw)⟩,fun F hF => hu F hF.1⟩

theorem hamilton_boundary {a b c : M} {x : Label → M} {i j : Label}
    (hi : AlgebraicIndependent k ![a,b,c]) (ht : Algebra.trdeg k M = 3)
    (hx : RootLabels a b c x) (hj : values x P j ≠ values x P i)
    (hd : (P.natDegree = 4 ∧ affRank k (values x P) i j = 2) ∨
      (P.natDegree = 5 ∧ affRank k (values x P) i j = 1)) :
    let B := normalize x P i j
    let g := septic a b c
    (∀ w, (critical 7 g).IsRoot w → eval w (derivative B) ≠ 0) ∧
    ∀ Q : M[X], Q.natDegree ≤ P.natDegree-4 →
      ∃! D : directions k (values x B), flow D.val 7 g B = g * Q ∧
        ∀ w, (critical 7 g).IsRoot w →
          D.val (target 7 g w) / target 7 g w = -(eval w Q) / (w * eval w (derivative B)) := by
  let B := normalize x P i j
  have he : B.natDegree = P.natDegree := normalize_degree hj
  have hr : rank k (values x B) = 7-1-B.natDegree := by
    rw [he,show values x B = normed (values x P) i j from normalize_values _ _ _ _]
    unfold affRank at hd
    omega
  have h := (hamilton hi ht).boundary hx.inj (hamilton_roots hx)
    (by omega) (by omega) (by omega) hr
  rw [show 3 + B.natDegree - 7 = P.natDegree - 4 by omega] at h
  exact h

end Septic.Motions
