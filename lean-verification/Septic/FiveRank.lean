import Septic.FixFour
import Septic.FourRepeated
import Septic.TargetGenus
import Septic.FreeParameter
import Septic.RankParameters

/-! Записка 46, §2. В любой пятёрке две координаты после
нормировки первых трёх алгебраически независимы. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : Label → M}
    {a b c d i j : Label} {A : Finset Label}

theorem rank_of_algebraic_labels {F : IntermediateField k M}
    (hx : ∀ i, IsAlgebraic F (x i)) : crossRank k x ≤ Algebra.trdeg k F := by
  have ha (i) : normalized x i ∈ algebraicClosure F M := by
    refine mem_algebraicClosure_iff.mpr ?_
    unfold normalized cross
    rw [div_eq_mul_inv]
    exact (((hx i).sub (hx 0)).mul ((hx 1).sub (hx 2))).mul
      (((hx i).sub (hx 2)).mul ((hx 1).sub (hx 0))).inv
  have hh := rank_bound (k := k) (x := x) (algebraicClosure F M) ha
  rwa [trdeg_eq_zero (R := F),add_zero] at hh

theorem frame_constants (k : Type) [Field k] [CharZero k] [Algebra k M] [CharZero M]
    (ht : Function.Injective t) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ l ∈ ({a,b,c,d} : Finset Label), fourFrame t a b c l ∈ k⟮fourFrame t a b c d⟯ := by
  obtain ⟨z,hz⟩ := three_anchor_values k ht hab hac hbc
  intro l hl
  by_cases he : l = d
  · subst l; exact mem_adjoin_simple_self _ _
  have hh : l ∈ ({a,b,c} : Finset Label) := by simpa [he] using hl
  rw [hz l hh]
  exact IntermediateField.algebraMap_mem _ _

variable [CharZero M] [CharZero k] [IsAlgClosed k]
theorem five_rank (r : Realizes k t) (ht : Function.Injective t) (hr : crossRank k t = 2)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hi : i ∉ ({a,b,c,d} : Finset Label)) :
    let z := fourFrame t a b c
    AlgebraicIndependent k ![z i,z d] := by
  intro z
  let A : Finset Label := {a,b,c,d}
  have hA : A.card = 4 := card_eq_four.mpr ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩
  have hf := free_cross r ht
  have hg := hf.frame ht hab hac hbc
  refine independent_pair_iff.mpr ⟨hf.other hab hac hbc had.symm hbd.symm hcd.symm,?_⟩
  intro hu
  let F := k⟮z d⟯
  have hh (j) : IsAlgebraic F (z j) := by
    by_cases hj : j ∈ A
    · exact algebraic_mem_of (frame_constants (d := d) k ht hab hac hbc j hj)
    obtain ⟨σ,hσ,hs⟩ := fixed_frame r hA hi hj (a := a) (b := b) (c := c)
      (by simp [A]) (by simp [A]) (by simp [A])
    have he (a : k) : IsAlgebraic F (σ (algebraMap k M a)) := by
      rw [σ.commutes]
      exact algebraic_mem_of (F.algebraMap_mem _)
    have hd (x) (hx : x ∈ ({z d} : Set M)) : IsAlgebraic F (σ x) := by
      rw [Set.mem_singleton_iff.mp hx,show σ (z d) = z d from hs d (by simp [A])]
      exact algebraic_mem_of (mem_adjoin_simple_self _ _)
    exact (show σ (z i) = z j from hσ) ▸ transport_adjoin σ.toRingEquiv.toRingHom he hd hu
  have he := (rank_of_algebraic_labels hh).trans (rank_simple (z d))
  rw [show crossRank k z = 2 from (hg.rank_eq k).trans hr] at he
  norm_num at he

end Septic
