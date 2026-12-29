import Septic.FrobeniusSquare

/-! Записка 54. §6. Координаты тензора в виде матрицы с нулевыми суммами строк. -/
namespace Septic.Frobenius
open Finset Module
open scoped Classical
variable {k : Type} [Field k]
open scoped TensorProduct
variable {E : Type} [AddCommGroup E] [Module k E]

noncomputable def component (k : Type) [Field k] (i : Label) : Dual k (U k) :=
  (LinearMap.proj i).comp (augmentation k).subtype

noncomputable def minor (k : Type) [Field k] (i j : Label) : Dual k (V k) :=
  exteriorPower.alternatingMapToDual k (U k) 2 ![component k i,component k j]

theorem minor_biv (i j : Label) (u v : U k) :
    minor k i j (biv u v) = u.val i * v.val j - u.val j * v.val i := by
  rw [minor,biv,exteriorPower.alternatingMapToDual_apply_ιMulti,Matrix.det_fin_two]
  rfl

noncomputable def entry (i j : Label) : E ⊗[k] V k →ₗ[k] E :=
  (TensorProduct.rid k E).toLinearMap.comp (TensorProduct.map LinearMap.id (minor k i j))

theorem entry_simple (i j : Label) (a : E) (u v : U k) :
    entry i j (a ⊗ₜ[k] biv u v) = (u.val i * v.val j - u.val j * v.val i) • a := by
  rw [entry,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,
    LinearEquiv.coe_coe,TensorProduct.rid_tmul,minor_biv]

noncomputable def entries : E ⊗[k] V k →ₗ[k] (Label → Label → E) :=
  LinearMap.pi fun i => LinearMap.pi fun j => entry i j

theorem entries_apply (t : E ⊗[k] V k) (i j : Label) : entries t i j = entry i j t := rfl

structure Balanced (w : Label → Label → E) : Prop where
  skew : ∀ i j, w j i = -w i j
  rows : ∀ i, ∑ j, w i j = 0

theorem entries_balanced (t : E ⊗[k] V k) : Balanced (entries t) := by
  refine tensor_induction (P:=fun x => Balanced (entries x)) t ?_ ?_ ?_
  · simp only [map_zero]
    constructor <;> simp
  · intro a u v
    constructor
    · intro i j
      rw [entries_apply,entries_apply,entry_simple,entry_simple,← neg_smul,neg_sub]
    intro i
    simp only [entries_apply,entry_simple,← sum_smul,sum_sub_distrib,← mul_sum,← sum_mul]
    rw [show ∑ j, v.val j = 0 from v.property,show ∑ j, u.val j = 0 from u.property,
      zero_mul,mul_zero,sub_zero,zero_smul]
  · intro x y hx hy
    rw [map_add]
    constructor
    · intro i j
      simp only [Pi.add_apply,hx.skew i j,hy.skew i j,neg_add]
    · intro i
      simp only [Pi.add_apply,sum_add_distrib,hx.rows,hy.rows,add_zero]

end Septic.Frobenius
