import Septic.MotionsInvariant

/-! Записка 61. §8. Любая тройка различных значений порождает всё поле двойных отношений. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
variable {d : ℕ}
variable {a b c e : M} {i j l : Fin n}

open IntermediateField
theorem finite_ratios_mem {T : IntermediateField k M}
    (hh : ∀ u, values x Q u ≠ 0) (hm : ∀ u, ratio x P Q u ∈ T) (v : Quad n) :
    allRatios x P Q v ∈ T := by
  rw [allRatios,ratios_of_finite hh]
  exact div_mem (mul_mem (sub_mem (hm _) (hm _)) (sub_mem (hm _) (hm _)))
    (mul_mem (sub_mem (hm _) (hm _)) (sub_mem (hm _) (hm _)))

namespace Frame
variable (h : Frame x P Q i j l)
include h

theorem same :
    allRatios x (chart x P Q i j l) (chart x P Q l j i) = allRatios x P Q :=
  ratios_combine h.determinant _ _ _

theorem nonzero : chart x P Q l j i ≠ 0 := by
  intro he
  have hh : values x (chart x P Q l j i) i ≠ 0 := h.anchors.2.1
  rw [he,values,eval_zero] at hh
  contradiction

theorem field (k : Type) [Field k] [Infinite k] [Algebra k M] (hc : IsCoprime P Q) :
    adjoin k (Set.range (allRatios x P Q)) = adjoin k (Set.range (ratios x P Q i j l)) := by
  let A := chart x P Q i j l
  let B := chart x P Q l j i
  let T := adjoin k (Set.range (ratios x P Q i j l))
  obtain ⟨p,hp,_⟩ := constant_chart k (Set.finite_range x) (h.coprime hc) h.nonzero
  have hh (u) : values x (avoid (algebraMap k M p) A B) u ≠ 0 := by
    have hu := hp (x u) (Set.mem_range_self u)
    rwa [coe_aeval_eq_eval] at hu
  have hm (u) : ratio x A B u ∈ T := by
    rw [show ratio x A B = _ from chart_ratio x P Q i j l]
    exact subset_adjoin _ _ (Set.mem_range_self u)
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨v,rfl⟩
    have he := finite_ratios_mem hh (avoid_mem hm p) v
    rw [ratios_avoid,show allRatios x A B = _ from h.same] at he
    exact he
  exact adjoin.mono _ _ _ (by rintro _ ⟨u,rfl⟩;exact ⟨(i,j,l,u),rfl⟩)

theorem rank_eq (k : Type) [Field k] [Infinite k] [Algebra k M] (hc : IsCoprime P Q) :
    projRank k x P Q = rank k (ratios x P Q i j l) := by
  unfold projRank rank
  rw [h.field k hc]

end Frame

end Septic.Motions
