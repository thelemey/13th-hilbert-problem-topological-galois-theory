import Septic.MotionsFirstMoment

/-! Записка 61. §7. Алгебраичность центрированной семёрки после деления на корень из момента и точный ранг. -/
namespace Septic.Motions
open Polynomial IntermediateField
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}
    {D : IntermediateField k M}
variable {i j : Label} {n : ℕ} {u : M}

noncomputable def scaled (y : Label → M) (u : M) (l : Label) := centerSeven y l / u

theorem center_norm [CharZero M] (y : Label → M) (i j : Label) :
    centerSeven (normed y i j) = scaled y (y j-y i) := by
  let v (l) := y l / (y j-y i)
  have he : normed y i j = fun l => v l + -(y i / (y j-y i)) := by
    funext l
    rw [normed,sub_div,sub_eq_add_neg]
  rw [he,centerSeven_add]
  funext l
  simp only [v,centerSeven,scaled,meanSeven,div_eq_mul_inv,Finset.sum_mul,sub_mul,mul_assoc]

theorem scaled_norm (y : Label → M) (i j : Label) (hu : u ≠ 0) :
    normed (scaled y u) i j = normed y i j := by
  funext l
  simp only [normed,scaled,centerSeven,← sub_div,sub_sub_sub_cancel_right,
    div_div_div_cancel_right₀ hu]

theorem scale_algebraic [CharZero M] (k : Type) [Field k] [Algebra k M] (hj : y j ≠ y i)
    (hn : 0 < n) (hu : u^n = moment y n) (l : Label) :
    IsAlgebraic (adjoin k (Set.range (normed y i j))) (scaled y u l) := by
  let T := adjoin k (Set.range (normed y i j))
  let a := y j-y i
  have ha : a ≠ 0 := sub_ne_zero.mpr hj
  have ht (r : Label) : normed y i j r ∈ T := subset_adjoin _ _ (Set.mem_range_self r)
  have hc (r : Label) : centerSeven y r / a ∈ T := by
    change scaled y (y j-y i) r ∈ T
    rw [← center_norm,centerSeven,meanSeven]
    exact sub_mem (ht r) (mul_mem (inv_mem (by simp)) (T.sum_mem fun r _ => ht r))
  have hs : (u/a)^n ∈ T := by
    rw [div_pow,hu,moment,div_eq_mul_inv,Finset.sum_mul]
    exact T.sum_mem fun r _ => by rw [← div_eq_mul_inv,← div_pow];exact pow_mem (hc r) _
  have hh : IsAlgebraic T (u/a) := IsAlgebraic.of_pow hn (algebraic_mem_of hs)
  rw [scaled,← div_div_div_cancel_right₀ ha]
  rw [div_eq_mul_inv]
  exact (algebraic_mem_of (hc l)).mul hh.inv

theorem scaled_rank [CharZero M] (k : Type) [Field k] [Algebra k M] (hj : y j ≠ y i)
    (hn : 0 < n) (hu : u^n = moment y n) (hz : u ≠ 0) :
    rank k (scaled y u) = affRank k y i j := by
  apply le_antisymm
  · exact algebraic_bound (d:=affRank k y i j) (cast_rank k (normed y i j)).ge
      (scale_algebraic k hj hn hu)
  have he := aff_le k (scaled y u) i j
  unfold affRank at *
  rwa [scaled_norm y i j hz] at he

end Septic.Motions
