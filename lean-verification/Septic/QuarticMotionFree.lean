import Septic.QuarticMotionVolumeSpan

/-! Записка 62. §6. Свободные тройки и переход от определителя к линейной независимости. -/
namespace Septic.QuarticMotion
open Equiv
open scoped Classical
variable {M I J : Type} [Field M] {u v w : I → M}

def Free (u v w : I → M) : Prop :=
  ∀ a b c : M, (∀ i, a*u i + b*v i + c*w i = 0) → a = 0 ∧ b = 0 ∧ c = 0

theorem Free.before (f : (I → M) →ₗ[M] (J → M)) (h : Free (f u) (f v) (f w)) :
    Free u v w := by
  intro a b c he
  have hh : a • u + b • v + c • w = 0 := funext he
  have ht := congrArg f hh
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_zero] at ht
  exact h a b c (congrFun ht)

theorem Free.shift (p q : M) (h : Free (u - p • v - q • w) v w) : Free u v w := by
  intro a b c he
  obtain ⟨ha,hb,hc⟩ := h a (b+a*p) (c+a*q) (by
    intro i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination he i)
  simpa [ha] using And.intro ha (And.intro hb hc)

theorem Free.cyclic (h : Free u v w) : Free v w u := by
  intro a b c he
  obtain ⟨hc,ha,hb⟩ := h c a b (by intro i;linear_combination he i)
  exact ⟨ha,hb,hc⟩

theorem nonzero_first {x y z : Fin 3 → M} (h : vol x y z ≠ 0) {a b c : M}
    (he : ∀ i, a*x i + b*y i + c*z i = 0) : a = 0 := by
  refine (mul_eq_zero.mp (show a*vol x y z = 0 from ?_)).resolve_right h
  unfold vol
  linear_combination (y 1*z 2-y 2*z 1)*he 0 + (y 2*z 0-y 0*z 2)*he 1 +
    (y 0*z 1-y 1*z 0)*he 2

theorem free_of_vol {x y z : Fin 3 → M} (h : vol x y z ≠ 0) : Free x y z := by
  intro a b c he
  refine ⟨nonzero_first h he,?_,?_⟩
  · rw [vol_cycle] at h
    exact nonzero_first h (b:=c) (c:=a) (by intro i;linear_combination he i)
  · rw [vol_cycle,vol_cycle y] at h
    exact nonzero_first h (b:=a) (c:=b) (by intro i;linear_combination he i)

end Septic.QuarticMotion
