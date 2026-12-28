import Septic.MaximalVector
import Septic.SplitLine

/-! Записка 48, §4. Восьмистолбцовая матрица [B₀ | −M_z B₀]
в произвольных координатах поля степени семь. Её миноры дают
ненулевой элемент пересечения W и zW. -/
namespace Septic
open Module Matrix
variable {E A : Type} [Field E] [Field A] [Algebra E A]
    (j : A ≃ₗ[E] (Fin 7 → E)) (b : (Fin 4 → E) →ₗ[E] A) (z : A)

def firstFour (v : Fin 8 → E) := fun i : Fin 4 => v (Fin.castAdd 4 i)
def lastFour (v : Fin 8 → E) := fun i : Fin 4 => v (Fin.natAdd 4 i)

def overlapRelationMap : (Fin 8 → E) →ₗ[E] (Fin 7 → E) where
  toFun v := j (b (firstFour v) - z*b (lastFour v))
  map_add' v w := by
    change j (b (firstFour v + firstFour w) - z*b (lastFour v + lastFour w)) = _
    simp only [map_add,mul_add,map_sub];abel
  map_smul' a v := by
    change j (b (a • firstFour v) - z*b (a • lastFour v)) = a • _
    rw [map_smul,map_smul,mul_smul_comm,← smul_sub,map_smul]

noncomputable def overlapMatrix := LinearMap.toMatrix' (overlapRelationMap j b z)

theorem overlap_apply (v : Fin 8 → E) :
    (overlapMatrix j b z).mulVec v = j (b (firstFour v) - z*b (lastFour v)) :=
  LinearMap.toMatrix'_mulVec _ _

theorem overlap_surjective
    (h : LinearMap.range b ⊔ timesSpan z (LinearMap.range b) = ⊤) :
    Function.Surjective (overlapMatrix j b z).mulVec := by
  intro w
  have hm : j.symm w ∈ LinearMap.range b ⊔ timesSpan z (LinearMap.range b) := by simp [h]
  obtain ⟨_,⟨u,rfl⟩,a,ha,he⟩ := Submodule.mem_sup.mp hm
  obtain ⟨_,⟨v,rfl⟩,rfl⟩ := mem_timesSpan.mp ha
  have hu : firstFour (Fin.append u (-v)) = u := funext (Fin.append_left _ _)
  have hv : lastFour (Fin.append u (-v)) = -v := funext (Fin.append_right _ _)
  exact ⟨Fin.append u (-v),by rw [overlap_apply,hu,hv,map_neg,mul_neg,sub_neg_eq_add,
    he,j.apply_symm_apply]⟩

noncomputable def overlapGenerator := b (firstFour (maximalVector (overlapMatrix j b z)))

theorem overlap_generator (hz : z ≠ 0) (hb : finrank E (LinearMap.range b) = 4)
    (h : LinearMap.range b ⊔ timesSpan z (LinearMap.range b) = ⊤) :
    let B := overlapMatrix j b z
    LinearMap.ker B.mulVecLin = Submodule.span E {maximalVector B} ∧
    overlapGenerator j b z ∈ overlap z (LinearMap.range b) ∧ overlapGenerator j b z ≠ 0 := by
  intro B
  have hs := overlap_surjective j b z h
  have hn := maximalVector_ne hs
  have he : b (firstFour (maximalVector B)) = z * b (lastFour (maximalVector B)) := by
    apply sub_eq_zero.mp
    apply j.injective
    rw [map_zero,← overlap_apply]
    exact maximalVector_kernel _
  refine ⟨?_,⟨⟨_,rfl⟩,mem_timesSpan.mpr ⟨_,⟨_,rfl⟩,he.symm⟩⟩,?_⟩
  · symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
        (LinearMap.mem_ker.mpr (maximalVector_kernel B))
    have hd := B.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective B.mulVecLin from hs),
      finrank_top] at hd
    simp only [finrank_pi,Fintype.card_fin] at hd
    rw [finrank_span_singleton hn]
    change 7 + finrank E (LinearMap.ker B.mulVecLin) = 8 at hd
    exact (Nat.add_left_cancel (show 7 + finrank E (LinearMap.ker B.mulVecLin) = 7 + 1 from hd)).symm
  · have hf := b.finrank_range_add_finrank_ker
    rw [hb,finrank_pi,Fintype.card_fin] at hf
    have hi := LinearMap.ker_eq_bot'.mp
      (show LinearMap.ker b = ⊥ from Submodule.finrank_eq_zero.mp (by omega))
    intro h0
    change b (firstFour (maximalVector B)) = 0 at h0
    have hm := hi _ (mul_eq_zero.mp (he.symm.trans h0) |>.resolve_left hz)
    apply hn
    change maximalVector B = 0
    exact funext fun l => Fin.addCases (m := 4) (n := 4) (motive := fun i => maximalVector B i = 0)
      (fun i => congrFun (hi _ h0) i) (fun i => congrFun hm i) l

end Septic
