import Septic.PriceNoAltSix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Записка 58. §8. Достижимость размерности пять у A₆. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}

open SixElements

noncomputable def sumSix (k : Type) [Field k] : (Fin 6 → k) →ₗ[k] k where
  toFun x := ∑ i, x i
  map_add' x y := by simp [sum_add_distrib]
  map_smul' c x := by simp [mul_sum]

noncomputable abbrev sixSpace (k : Type) [Field k] := LinearMap.ker (sumSix k)

theorem six_dim (k : Type) [Field k] : finrank k (sixSpace k) = 5 := by
  have he : Function.Surjective (sumSix k) := by
    intro c
    refine ⟨fun i => if i = 0 then c else 0,?_⟩
    change ∑ i : Fin 6, (if i = 0 then c else 0) = c
    simp
  have hh := (sumSix k).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr he,finrank_top,finrank_self,
    finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
  unfold sixSpace
  omega

noncomputable def sixModel (k : Type) [Field k] :
    SixElements.A →* Module.End k (sixSpace k) where
  toFun g := {
    toFun := fun x => ⟨fun i => x.val (g.val⁻¹ i),by
      change ∑ i, x.val (g.val⁻¹ i) = 0
      exact (Equiv.sum_comp g.val⁻¹ x.val).trans x.property⟩
    map_add' := by intros;rfl
    map_smul' := by intros;rfl }
  map_one' := by apply LinearMap.ext;intro x;rfl
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext i
    change x.val ((g.val * h.val)⁻¹ i) = x.val (h.val⁻¹ (g.val⁻¹ i))
    rw [mul_inv_rev,Perm.mul_apply]

theorem six_nontrivial (k : Type) [Field k] : sixModel k ≠ 1 := by
  let v (i : Fin 6) : k := (if i = 0 then 1 else 0) - (if i = 2 then 1 else 0)
  have hv : v ∈ sixSpace k := by
    change ∑ i, v i = 0
    simp [v,sum_sub_distrib]
  intro h
  have he := DFunLike.congr_fun (DFunLike.congr_fun h SixElements.a) (⟨v,hv⟩ : sixSpace k)
  have hh := congrArg (fun w : sixSpace k => w.val 1) he
  change v (SixElements.a.val⁻¹ 1) = v 1 at hh
  rw [show SixElements.a.val⁻¹ 1 = 0 by decide] at hh
  change (1:k) - 0 = 0 - 0 at hh
  simp at hh

theorem six_minimum (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    (sixModel k ≠ 1 ∧ finrank k (sixSpace k) = 5) ∧
    ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (r : SixElements.A →* Module.End k V), r ≠ 1 → 5 ≤ finrank k V :=
  ⟨⟨six_nontrivial k,six_dim k⟩,fun _ _ _ _ r hr => alt_six_dimension r hr⟩

end JM

end Septic.Price
