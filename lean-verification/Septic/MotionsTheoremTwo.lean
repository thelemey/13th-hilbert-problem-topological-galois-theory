import Septic.MotionsProjective
import Septic.MotionsHamilton

/-! Записка 61. Теорема 2. Проективный ранг по трём меткам и по всему набору двойных отношений. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
variable {d : ℕ}
variable {a b c e : M} {i j l : Fin n}

abbrev Quad (n : ℕ) := Fin n × Fin n × Fin n × Fin n

noncomputable def allRatios (x : Fin n → M) (P Q : M[X]) (u : Quad n) :=
  ratios x P Q u.1 u.2.1 u.2.2.1 u.2.2.2

noncomputable def projRank (k : Type) [Field k] [Algebra k M] (x : Fin n → M) (P Q : M[X]) :=
  rank k (allRatios x P Q)

theorem frame_le (k : Type) [Field k] [Algebra k M] (x : Fin n → M) (P Q : M[X])
    (i j l : Fin n) : rank k (ratios x P Q i j l) ≤ projRank k x P Q := by
  have he : Set.range (ratios x P Q i j l) ⊆ Set.range (allRatios x P Q) := by
    rintro _ ⟨u,rfl⟩
    exact ⟨(i,j,l,u),rfl⟩
  let e := IntermediateField.inclusion (IntermediateField.adjoin.mono k _ _ he)
  have ht := trdeg_le_of_injective e e.injective
  rw [← cast_rank k (ratios x P Q i j l),← cast_rank k (allRatios x P Q),Nat.cast_le] at ht
  exact ht

theorem Family.theorem_two [CharZero M] (h : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hn : n.Prime) (hc : IsCoprime P Q) (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (hd : d < n) (ha : Frame x P Q i j l) :
    min m (n-1-2*d) ≤ rank k (ratios x P Q i j l) ∧
    min m (n-1-2*d) ≤ projRank k x P Q := by
  have he := h.rational_lower hi hx hn ha.distinct (ha.coprime hc)
    (chart_degree x hp hq i j l) (chart_degree x hp hq l j i) hd
  rw [chart_ratio] at he
  exact ⟨he,he.trans (frame_le _ _ _ _ _ _ _)⟩

theorem quadratic_septic [CharZero M] {a b c : M} {x : Label → M} {i j l : Label}
    (hi : AlgebraicIndependent k ![a,b,c]) (ht : Algebra.trdeg k M = 3)
    (hx : RootLabels a b c x) (hc : IsCoprime P Q) (hp : P.natDegree ≤ 2)
    (hq : Q.natDegree ≤ 2) (ha : Frame x P Q i j l) :
    2 ≤ rank k (ratios x P Q i j l) ∧ 2 ≤ projRank k x P Q :=
  (hamilton hi ht).theorem_two hx.inj (hamilton_roots hx) (by decide)
    hc hp hq (by decide) ha

end Septic.Motions
