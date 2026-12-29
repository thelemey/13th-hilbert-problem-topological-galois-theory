import Septic.HasseBranchEigen

/-! Записка 55. §4. Свободный модуль инвариантов в базисе собственных векторов инерции. -/
namespace Septic.HasseWitt
open Finset Frobenius PowerSeries
open scoped Classical PowerSeries
variable {k : Type} [Field k]

namespace Branch

variable {ι : Type} (P : ι → Prop)

noncomputable def scale (k : Type) [Field k] (i : ι) : k⟦X⟧ := if P i then X else 1

noncomputable def lift (k : Type) [Field k] :
    (ι → k⟦X⟧) →ₛₗ[(ram k).toRingHom] (ι → k⟦X⟧) where
  toFun x i := scale P k i * ram k (x i)
  map_add' x y := by funext i;simp only [Pi.add_apply,map_add,mul_add]
  map_smul' c x := by
    funext i
    change scale P k i * ram k (c*x i) = ram k c * (scale P k i * ram k (x i))
    rw [map_mul,mul_left_comm]

noncomputable def deck (k : Type) [Field k] :
    (ι → k⟦X⟧) →ₛₗ[rescale (-1:k)] (ι → k⟦X⟧) where
  toFun x i := (if P i then -1 else 1) * rescale (-1:k) (x i)
  map_add' x y := by funext i;simp only [Pi.add_apply,map_add,mul_add]
  map_smul' c x := by
    funext i
    change _ * rescale (-1:k) (c*x i) = rescale (-1:k) c * (_ * rescale (-1:k) (x i))
    rw [map_mul,mul_left_comm]

theorem lift_apply (x : ι → k⟦X⟧) (i : ι) :
    lift P k x i = scale P k i * ram k (x i) := rfl

theorem deck_apply (x : ι → k⟦X⟧) (i : ι) :
    deck P k x i = (if P i then -1 else 1) * rescale (-1:k) (x i) := rfl

theorem lift_inj : Function.Injective (lift P k) := by
  intro x y he
  funext i
  have hn : scale P k i ≠ 0 := by
    unfold scale
    split
    · exact X_ne_zero
    exact one_ne_zero
  exact injective k (mul_left_cancel₀ hn (congrFun he i))

theorem deck_lift (x : ι → k⟦X⟧) : deck P k (lift P k x) = lift P k x := by
  funext i
  rw [deck_apply,lift_apply,map_mul,ram_fixed,scale]
  split <;> simp

variable [CharP k 17]

theorem descends (y : ι → k⟦X⟧) (hy : deck P k y = y) :
    ∃! x, lift P k x = y := by
  have hh (i : ι) : ∃ f, scale P k i * ram k f = y i := by
    have he := congrFun hy i
    rw [deck_apply] at he
    unfold scale
    split
    · rename_i h
      rw [if_pos h,neg_one_mul,neg_eq_iff_eq_neg] at he
      obtain ⟨f,hf,_⟩ := odd_series he
      exact ⟨f,hf.symm⟩
    rename_i h
    rw [if_neg h,one_mul] at he
    obtain ⟨f,hf,_⟩ := even_series he
    exact ⟨f,by rw [one_mul,hf]⟩
  choose x hx using hh
  have he : lift P k x = y := funext hx
  exact ⟨x,he,fun _ h => lift_inj P (h.trans he.symm)⟩


end Branch

end Septic.HasseWitt
