import Septic.NinetyHodgeMetric
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Записка 52. §4. Определитель Грама базиса eᵢ−e₆ равен семи. -/
namespace Septic.Ninety
open Finset Matrix Module
open scoped Classical TensorProduct
namespace Hodge
open exteriorPower
variable {k : Type} [Field k]

theorem delta_at (k : Type) [Field k] (i j : Label) :
    (delta k i).val j = (if j = i then 1 else 0) - (if j = 6 then 1 else 0) := by
  have ht : total k (Pi.single i 1) = 1 := by
    change ∑ j, (Pi.single i 1 : Ambient k) j = 1
    simp [Pi.single_apply]
  change (Pi.single i 1 : Ambient k) j -
    (Pi.single (6 : Label) (total k (Pi.single i 1)) : Ambient k) j = _
  rw [ht]
  simp [Pi.single_apply]

theorem gram_mat (k : Type) [Field k] :
    (Matrix.of fun i j : Fin 6 => metric k (delta k i.castSucc) (delta k j.castSucc)) =
      1 + replicateCol Unit (fun _ => (1:k)) * replicateRow Unit (fun _ => (1:k)) := by
  apply Matrix.ext
  intro i j
  have ne (a : Fin 6) : (a.castSucc : Label) ≠ 6 :=
    (show (a.castSucc : Label) < 6 from a.isLt).ne
  simp [metric_delta,delta_at,ne,Ne.symm (ne j),Matrix.one_apply,Matrix.mul_apply]

theorem gram_det (k : Type) [Field k] :
    (Matrix.of fun i j : Fin 6 => metric k (delta k i.castSucc) (delta k j.castSucc)).det = 7 := by
  rw [gram_mat,det_one_add_replicateCol_mul_replicateRow]
  norm_num [dotProduct]

theorem delta_span (k : Type) [Field k] :
    Submodule.span k (Set.range fun i : Fin 6 => delta k i.castSucc) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  have hh : ∑ i : Fin 6, x.val i.castSucc • delta k i.castSucc = x := by
    apply Subtype.ext
    change (standard k).subtype (∑ i : Fin 6, x.val i.castSucc • delta k i.castSucc) = x.val
    rw [map_sum]
    funext j
    rw [Finset.sum_apply]
    have hx : ∑ a : Fin 7, x.val a = 0 := x.property
    rw [Fin.sum_univ_castSucc] at hx
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have h (i : Fin 6) : Fin.last 6 ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
      have hb (i : Fin 6) : (delta k i.castSucc).val (Fin.last 6) = -1 := by
        rw [delta_at,if_neg (h i),if_pos (show Fin.last 6 = (6:Label) from rfl),zero_sub]
      simp only [map_smul,Submodule.subtype_apply,Pi.smul_apply,smul_eq_mul,hb,
        mul_neg,mul_one,sum_neg_distrib]
      exact (neg_eq_iff_add_eq_zero.mpr hx)
    have hu : (i.castSucc : Label) ≠ 6 := (show (i.castSucc : Label) < 6 from i.isLt).ne
    simp [delta_at,hu]
  rw [← hh]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i)))

end Hodge

end Septic.Ninety
