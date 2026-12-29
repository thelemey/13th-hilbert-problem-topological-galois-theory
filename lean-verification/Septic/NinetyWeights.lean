import Septic.NinetyCoordinates

/-! Записка 52. Переход от собственных весов к минимальным допустимым порядкам. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {m n e : ℤ} {π : M} {ι : Type} [Fintype ι]
open Matrix
variable [DecidableEq ι] {A : Matrix ι ι M} {C : Matrix ι ι k} {r : ι → ℤ}
variable {V : Submodule k⟮s⟯ (ι → M)} {u : ι → M}

theorem residue_floor {t j : ℤ} (he : 0 < e) (ht : n ≤ t) (hj : t ≡ -j [ZMOD e]) :
    n + ((-n-j)%e) ≤ t ∧ (n + ((-n-j)%e) < t → n+e ≤ t) := by
  have hh : (t-n)%e = (-n-j)%e := by
    rw [show -n-j = -j-n by ring]
    exact hj.sub_right n
  have hp := Int.emod_add_mul_ediv (t-n) e
  have hd : 0 ≤ (t-n)/e := Int.ediv_nonneg (by omega) he.le
  rw [← hh]
  constructor
  · have := mul_nonneg he.le hd
    omega
  intro hl
  have hx : 0 < (t-n)/e := by
    by_contra! h
    rw [le_antisymm h hd,mul_zero] at hp
    omega
  have hu := mul_le_mul_of_nonneg_left (show 1 ≤ (t-n)/e by omega) he.le
  have := Int.emod_nonneg (t-n) he.ne'
  omega

structure WeightChart (w : Place k M) (V : Submodule k⟮s⟯ (ι → M)) (e : ℤ) where
  positive : 0 < e
  matrix : Matrix ι ι k
  invertible : matrix.det ≠ 0
  weight : ι → ℤ
  congruent : ∀ u ∈ V, ∀ i, (liftMatrix M matrix *ᵥ u) i ≠ 0 →
    placeOrder w.val ((liftMatrix M matrix *ᵥ u) i) ≡ -(weight i) [ZMOD e]

namespace WeightChart

variable (P : WeightChart w V e)

noncomputable def length (c : ℤ) : ℤ := ∑ i, (c-P.weight i)%e

theorem lower (hu : u ∈ V) (hb : BoundedAt w n u) (i : ι) :
    AtLeast w (n + ((-n-P.weight i)%e)) ((liftMatrix M P.matrix *ᵥ u) i) := by
  by_cases hx : (liftMatrix M P.matrix *ᵥ u) i = 0
  · rw [hx]; exact AtLeast.zero _ _
  have hh := (atLeast_iff hx).mp (hb.change P.matrix i)
  exact (atLeast_iff hx).mpr (residue_floor P.positive hh (P.congruent u hu i hx)).1

theorem next_bound (hu : u ∈ V) (hb : BoundedAt w n u)
    (hh : ∀ i, AtLeast w (n + ((-n-P.weight i)%e)+1) ((liftMatrix M P.matrix *ᵥ u) i)) :
    BoundedAt w (n+e) u := by
  apply (bounded_change P.invertible).mp
  intro i
  by_cases hx : (liftMatrix M P.matrix *ᵥ u) i = 0
  · rw [hx]; exact AtLeast.zero _ _
  have ha := (atLeast_iff hx).mp (hb.change P.matrix i)
  have ht := (atLeast_iff hx).mp (hh i)
  exact (atLeast_iff hx).mpr ((residue_floor P.positive ha (P.congruent u hu i hx)).2 (by omega))

end WeightChart

end Septic.Ninety
