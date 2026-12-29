import Septic.HasseOrdering

/-! Записка 55. §4. В каждом ветвящемся слое можно нумеровать совпавшие корни метками 1 и 2. -/
namespace Septic.HasseWitt
open Finset Frobenius
open Polynomial hiding constantCoeff
open scoped Classical PowerSeries
variable {k : Type} [Field k] {a b : k}

namespace Branch
open PowerSeries (constantCoeff rescale)
local notation "Z" => PowerSeries.X
local notation "η" => PowerSeries.C
variable {Q : k[X]}
set_option maxHeartbeats 600000

open Equiv

theorem renumber {i j : Label} (hi : i ≠ j) : ∃ p : Perm Label, p 1 = i ∧ p 2 = j := by
  let e := swap (1:Label) i
  have he : e 1 = i := swap_apply_left _ _
  have hn : (1:Label) ≠ e.symm j := by
    intro h
    exact hi (he.symm.trans ((congrArg e h).trans (e.apply_symm_apply j)))
  refine ⟨(swap (2:Label) (e.symm j)).trans e,?_,?_⟩
  · rw [trans_apply,swap_apply_of_ne_of_ne (by decide : (1:Label) ≠ 2) hn,he]
  rw [trans_apply,swap_apply_left,apply_symm_apply]

variable [CharP k 17] [IsAlgClosed k]

theorem residues (ha : (disc (X:k[X])).IsRoot a) :
    ∃ u : Label → k, sevenPolynomial u = family a ∧ u 1 = u 2 := by
  obtain ⟨L,t,z,_,m⟩ := model k
  letI := charP_of_injective_algebraMap' k L 17
  obtain ⟨w,hv⟩ := place_exists m.properties.1 m.trans a
  obtain ⟨u,hu,he⟩ := reduction m.roots m.properties.1 hv
  obtain ⟨i,j,_,hi,_,hh,_⟩ := m.branching hv hu he ha
  obtain ⟨p,hp,hq⟩ := renumber hi
  refine ⟨u ∘ p,?_,by rw [Function.comp_apply,Function.comp_apply,hp,hq,hh]⟩
  rw [← he]
  exact Equiv.prod_comp p (fun i => X-C (u i))

theorem ordinary_label {u : Label → k} (he : sevenPolynomial u = family a) (hu : u 1 = u 2)
    (i : Label) (hi : i ≠ 1) (hj : i ≠ 2) :
    (family a).IsRoot (u i) ∧ (family a).derivative.eval (u i) ≠ 0 := by
  have hr : (family a).IsRoot (u i) := by
    rw [← he,IsRoot,sevenPolynomial,pointsPolynomial,eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  refine ⟨hr,fun hd => ?_⟩
  have hm := (one_lt_rootMultiplicity_iff_isRoot (show family a ≠ 0 from
    (monic_septic _ _ _).ne_zero)).mpr ⟨hr,hd⟩
  exact (isolated he (by decide : (1:Label) ≠ 2) hu).2 i hi hj 1 hi.symm
    (at_most_one hm (repeat_of_eq he (by decide : (1:Label) ≠ 2) hu))


end Branch

end Septic.HasseWitt
