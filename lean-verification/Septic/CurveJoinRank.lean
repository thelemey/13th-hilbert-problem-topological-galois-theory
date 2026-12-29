import Septic.ConstantJoinCurve

/-! Записка 51. Ранг композита с кривой можно вычислять по любой непостоянной функции. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}
open IntermediateField
variable {k : Type} [Field k] [Algebra k M] {D : IntermediateField k M}
    {u : Label → M}

open scoped IntermediateField

theorem curve_join_le {P : IntermediateField k M}
    (hd : Algebra.trdeg k D = 1) (ha : a ∈ D) (ht : Transcendental k a) :
    P ⊔ D ≤ (algebraicClosure (P⟮a⟯.restrictScalars k) M).restrictScalars k := by
  let J := P⟮a⟯.restrictScalars k
  refine sup_le (fun z hz => (algebraicClosure J M).algebraMap_mem
    (⟨z,P⟮a⟯.algebraMap_mem (⟨z,hz⟩ : P)⟩ : J)) ?_
  intro z hz
  change z ∈ algebraicClosure J M
  rw [mem_algebraicClosure_iff]
  by_contra hn
  have he : AlgebraicIndependent k ![z,a] :=
    free_cons (algebraicIndependent_iff_transcendental.mpr ht)
      (by intro i; fin_cases i; exact (show a ∈ J from mem_adjoin_simple_self P a))
      (show Transcendental J z from hn)
  have he' : AlgebraicIndependent k ![(⟨z,hz⟩ : D),⟨a,ha⟩] := by
    apply AlgebraicIndependent.of_comp D.val
    convert he using 1
    funext j;fin_cases j <;> rfl
  have hh := he'.cardinalMk_le_trdeg
  simp [hd] at hh

theorem curve_join_rank {P : IntermediateField k M}
    (hd : Algebra.trdeg k D = 1) (ha : a ∈ D) (ht : Transcendental k a)
    (hj : Algebra.trdeg k (↥(P ⊔ D)) = 3) : Algebra.trdeg k P⟮a⟯ = 3 := by
  let J := P⟮a⟯.restrictScalars k
  have he : P⟮a⟯.restrictScalars k ≤ P ⊔ D := by
    rw [restrictScalars_adjoin_eq_sup]
    exact sup_le_sup_left (adjoin_simple_le_iff.mpr ha) _
  have hl := curve_join_le (P:=P) hd ha ht
  have hm := trdeg_le_of_injective (inclusion hl) (inclusion hl).injective
  change Algebra.trdeg k (↥(P ⊔ D)) ≤ Algebra.trdeg k (algebraicClosure J M) at hm
  rw [Curve.closure_dimension,hj] at hm
  exact le_antisymm ((trdeg_le_of_injective (inclusion he) (inclusion he).injective).trans hj.le) hm

end Septic.Parameters
