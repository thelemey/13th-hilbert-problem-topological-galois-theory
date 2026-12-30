import Septic.NinetyHodgeCube

/-! Записка 52. §4. Каждая половина имеет размерность десять, координаты считываются на осях. -/
namespace Septic.Ninety
open Finset Matrix Module
open Equiv Equiv.Perm
namespace Hodge
variable {k : Type} [Field k] {s : k}

def synth (s : k) : (Row → k) →ₗ[k] Tensor k where
  toFun x := ∑ i, x i • coeff s i
  map_add' _ _ := by simp [add_smul,sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum,MulAction.mul_smul]

abbrev side (s : k) := LinearMap.range (synth s)

theorem synth_apply (s : k) (x : Row → k) (a b c : Label) :
    synth s x a b c = ∑ i, x i * coeff s i a b c := by
  simp only [synth,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

variable [CharZero k]

theorem on_axes (s : k) (x : Row → k) (j : Row) :
    synth s x (axes j).1 (axes j).2.1 (axes j).2.2 = x j := by
  have hh (i : Row) : coeff s i (axes j).1 (axes j).2.1 (axes j).2.2 =
      if i = j then 1 else 0 := by
    change action s 1 i j = _
    rw [action_one,Matrix.one_apply]
  simp [synth_apply,hh]

theorem synth_injective (s : k) : Function.Injective (synth s) := by
  intro x y he
  funext j
  rw [← on_axes s x j,he,on_axes]

theorem side_rank (s : k) : finrank k (side s) = 10 := by
  rw [side,LinearMap.finrank_range_of_inj (synth_injective _)]
  simp [Row]

theorem side_le (s : k) : side s ≤ cube k := by
  rintro _ ⟨x,rfl⟩
  change (∑ i, x i • coeff s i) ∈ cube k
  exact Submodule.sum_mem _ (fun i _ => (cube k).smul_mem (x i) (coeff_mem s i))

theorem star_side (hs : s^2 = -7) {f : Tensor k} (h : f ∈ side s) : IsStar f (s • f) := by
  obtain ⟨x,rfl⟩ := h
  intro a b c hab hbc
  rw [Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,synth_apply]
  change starAt a b c (∑ i, x i • coeff s i) = _
  rw [map_sum,Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,star_coeff hs i a b c hab hbc]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

omit [CharZero k] in
theorem opposite (hs : s^2 = -7) : (-s)^2 = -7 := by simp [hs]

theorem distinct (hs : s^2 = -7) : s ≠ -s := by
  intro he
  rw [alt_zero he] at hs
  norm_num at hs

theorem disjoint (hs : s^2 = -7) : Disjoint (side s) (side (-s)) := by
  apply Submodule.disjoint_def.mpr
  intro f h h'
  have he : s • f = (-s) • f :=
    (star_side hs h).unique ((cube k).smul_mem _ (side_le _ h))
      ((cube k).smul_mem _ (side_le _ h')) (star_side (opposite hs) h')
  have hz : (s - -s) • f = 0 := by rw [sub_smul,he,sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (distinct hs))

end Hodge

end Septic.Ninety
