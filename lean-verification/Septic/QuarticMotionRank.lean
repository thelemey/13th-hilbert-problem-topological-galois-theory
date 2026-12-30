import Septic.QuarticMotionDirection
import Septic.MotionsTheoremOne
import Septic.Constants

/-! Записка 62. §§1,5. Ранг два и существование направления с аффинной скоростью. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open IntermediateField
variable {K E : IntermediateField k M} {L : IntermediateField K M} {a b z u v : M}

variable [CharZero M]

theorem rank_iff (hf : Family k 7 3 (septic a b z)) (hx : RootLabels a b z x)
    (hp : P.natDegree = 4) (hy : values x P 1 ≠ values x P 0) :
    (affRank k (values x P) 0 1 ≤ 2 ↔ affRank k (values x P) 0 1 = 2) ∧
    (affRank k (values x P) 0 1 = 2 ↔
      ∃ D : Derivation k M M, D ≠ 0 ∧ Flat D (values x P)) := by
  let y := normed (values x P) 0 1
  let F := adjoin k (Set.range y)
  have he : Algebra.trdeg k M = 3 := by
    rw [← hf.basis.cardinalMk_eq_trdeg,Cardinal.mk_fin]
    norm_num
  have hc : (affRank k (values x P) 0 1 : Cardinal) = Algebra.trdeg k F := cast_rank k y
  have hl := (hf.theorem_one hx.inj (hamilton_roots hx) (by omega) hy).1
  rw [hp] at hl
  refine ⟨⟨fun h => h.antisymm hl,fun h => h.le⟩,?_⟩
  constructor
  · intro hm
    obtain ⟨D,hd,h⟩ := exists_direction F (by rw [← hc,he,hm];norm_num)
    exact ⟨D,hd,flat_of_ratios hy (fun i => h _ (subset_adjoin k _ (Set.mem_range_self i)))⟩
  rintro ⟨D,hd,h⟩
  have hh : F ≤ constants D := adjoin_le_iff.mpr (by rintro _ ⟨l,rfl⟩;exact h.ratios 0 1 l)
  have hu := (trdeg_le_of_injective (inclusion hh) (inclusion hh).injective).trans_lt
    (trdeg_constants D hd he)
  rw [← hc] at hu
  have ht : affRank k (values x P) 0 1 < 3 := by exact_mod_cast hu
  omega

end Septic.QuarticMotion
