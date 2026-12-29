import Septic.HasseCechSymmetry

/-! Записка 55. §3. Усреднение представителей и границ. Инварианты коммутируют с когомологиями двух карт. -/
namespace Septic.HasseWitt
open Finset Equiv Module
open scoped Classical
variable {k E D : Type} [Field k] [AddCommGroup E] [AddCommGroup D] [Module k E] [Module k D]

namespace Cech

namespace Symmetry

variable {A : Charts k E} (R : Symmetry A)

theorem proj_mem (U : Submodule k E) (h : ∀ g, ∀ x ∈ U, R.op g x ∈ U) {x : E}
    (hx : x ∈ U) : R.project x ∈ U := by
  rw [proj_apply]
  exact U.smul_mem _ (U.sum_mem (fun g _ => h g _ hx))

theorem respects : A.Respects A R.project :=
  ⟨fun _ h => R.proj_mem _ (fun g => (R.preserves g).left) h,
    fun _ h => R.proj_mem _ (fun g => (R.preserves g).right) h,
    fun _ h => R.proj_mem _ (fun g => (R.preserves g).overlap) h⟩

theorem proj_chain (x : A.overlap) :
    R.respects.onOverlap x =
      (Fintype.card (Perm Label) : k)⁻¹ • ∑ g, (R.preserves g).onOverlap x := by
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower,Submodule.coe_sum]
  exact R.proj_apply x.val

theorem averaged_class (x : A.overlap) :
    A.classOf (R.respects.onOverlap x) =
      (Fintype.card (Perm Label) : k)⁻¹ • ∑ g, R.onCoh g (A.classOf x) := by
  rw [R.proj_chain,map_smul,map_sum]
  rfl

variable [CharP k 17]

theorem fixed_lift {q : A.Coh} (h : R.fixed q) :
    ∃ x : A.overlap, R.invariant x.val ∧ A.classOf x = q := by
  obtain ⟨x,rfl⟩ := A.onto q
  refine ⟨R.respects.onOverlap x,R.proj_fixed x.val,?_⟩
  rw [R.averaged_class,sum_congr rfl (fun g _ => h g),sum_const,card_univ,
    ← Nat.cast_smul_eq_nsmul k,inv_smul_smul₀ (group_unit k)]

theorem boundary_lift (x : A.overlap) (hx : R.invariant x.val) (hz : A.classOf x = 0) :
    ∃ y u : E, R.invariant y ∧ y ∈ A.left ∧ R.invariant u ∧ u ∈ A.right ∧ x.val = y + u := by
  obtain ⟨l,hl,r,hr,he⟩ := (A.zero_iff x).mp hz
  exact ⟨_,_,R.proj_fixed l,R.respects.left l hl,R.proj_fixed r,R.respects.right r hr,
    by rw [← map_add,he,R.proj_fix hx]⟩

end Symmetry


end Cech

end Septic.HasseWitt
