import Septic.FrobeniusRational
import Septic.FrobeniusLine

/-! Записка 54. §4. Поля первой и второй карт. Степень над полем абсциссы и род симметрического поля. -/
namespace Septic.Frobenius
open Finset Polynomial IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [IsAlgClosed F] [Field M] [CharP M 17] [Algebra F M]
    {x : M} {v : Valuation M ℤᵐ⁰}
open Module
variable {d : Derivation F M M} {t w : M} {a : F}
    (h : CurveField F M) (ht : Transcendental F t) (hd : finrank F⟮t⟯ M ≤ 2)

open Descent

theorem simple_genus (ht : Transcendental F t) :
    CurveField F F⟮t⟯ ∧ holomorphicSpace F F⟮t⟯ = ⊥ ∧ finrank F (holomorphicSpace F F⟮t⟯) = 0 := by
  let R := F⟮t⟯
  have hh : CurveField F R := ⟨top_fg (fg_adjoin_of_finite (Set.finite_singleton t)),trdeg_singleton ht⟩
  let x : R := ⟨t,mem_adjoin_simple_self F t⟩
  have hx : Transcendental F x := fun ha => ht (ha.algHom R.val)
  have he : F⟮x⟯ = ⊤ := by
    apply IntermediateField.map_injective R.val
    rw [adjoin_map,Set.image_singleton]
    ext a
    exact ⟨fun ha => ⟨⟨a,ha⟩,trivial,rfl⟩,by rintro ⟨u,_,rfl⟩;exact u.property⟩
  have hd : finrank F⟮x⟯ R = 1 := by rw [he,IntermediateField.finrank_top]
  exact ⟨hh,line_space hh hx hd,line_genus hh hx hd⟩

omit [CharP M 17] [IsAlgClosed F] in
theorem double_field (ht : Transcendental F t) (hc : w^2 = cubic t)
    (hg : ordered F t w = ⊤) : CurveField F M ∧ finrank F⟮t⟯ M ≤ 2 := by
  have hw : w^2 ∈ F⟮t⟯ := by
    let x : F⟮t⟯ := ⟨t,mem_adjoin_simple_self _ _⟩
    rw [hc,cubic]
    exact (7*x^3-5*x+2).property
  have he : enlarge F⟮t⟯ w = ⊤ := by
    apply top_unique
    refine hg.ge.trans (adjoin_le_iff.mpr ?_)
    exact Set.insert_subset (le_enlarge _ w (mem_adjoin_simple_self F t))
      (Set.singleton_subset_iff.mpr (mem_enlarge _ w))
  have hd := (square_over hw).divides
  rw [he,degree_to_top] at hd
  letI : FiniteDimensional F⟮t⟯ M := finite_of_finrank_pos (Nat.pos_of_dvd_of_pos hd (by decide))
  refine ⟨⟨?_,?_⟩,Nat.le_of_dvd (by decide) hd⟩
  · rw [← hg]
    exact fg_adjoin_of_finite (by simp)
  rw [trdeg_step_external ht,trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic F⟮t⟯ M),
    add_zero]

omit [CharP M 17] [IsAlgClosed F] in
theorem lift_pair {A : IntermediateField F M} {x y : A}
    (hg : ordered F x.val y.val = A) : ordered F x y = ⊤ := by
  apply IntermediateField.map_injective A.val
  rw [ordered,adjoin_map,Set.image_insert_eq,Set.image_singleton]
  change ordered F x.val y.val = _
  rw [hg]
  ext a
  exact ⟨fun ha => ⟨⟨a,ha⟩,trivial,rfl⟩,by rintro ⟨u,_,rfl⟩;exact u.property⟩

end Septic.Frobenius
