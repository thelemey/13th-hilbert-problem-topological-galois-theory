import Septic.CurveIndexStarRotations

/-! Записка 04. §7. Подгруппа проективного стабилизатора и её характер. -/
namespace Septic.CurveIndex
open Finset Equiv
open scoped Classical
variable {k : Type} [Field k] {x : Label → k} {g : A7} {t : k}

theorem Scales.mul {a : A7} {b : k} (ht : Scales x g t) (hb : Scales x a b) :
    Scales x (g*a) (t*b) := by
  intro i
  exact (ht (a.val i)).trans (by rw [hb,mul_assoc])

theorem Scales.inv (ht : Scales x g t) (hn : t ≠ 0) : Scales x g⁻¹ t⁻¹ := by
  intro i
  have he := ht (g.val.symm i)
  rw [g.val.apply_symm_apply] at he
  rw [he,inv_mul_cancel_left₀ hn]
  rfl

def projectiveStabilizer (x : Label → k) : Subgroup A7 where
  carrier := {g | ∃ t, t ≠ 0 ∧ Scales x g t}
  one_mem' := ⟨1,one_ne_zero,fun i => (one_mul _).symm⟩
  mul_mem' := by
    rintro g a ⟨t,ht,ht'⟩ ⟨b,hb,hb'⟩
    exact ⟨t*b,mul_ne_zero ht hb,ht'.mul hb'⟩
  inv_mem' := by
    rintro g ⟨t,ht,ht'⟩
    exact ⟨t⁻¹,inv_ne_zero ht,ht'.inv ht⟩

noncomputable def factor (p : projectiveStabilizer x) : k := Classical.choose p.property

theorem scales_factor (p : projectiveStabilizer x) : Scales x p.val (factor p) :=
  (Classical.choose_spec p.property).2

theorem Star.factor_injective [CharZero k] (h : Star x) :
    Function.Injective (factor (x:=x)) := by
  intro p q hp
  have hs := (scales_factor p).mul ((scales_factor q).inv (h.scalar_ne (scales_factor q)))
  rw [hp,mul_inv_cancel₀ (h.scalar_ne (scales_factor q))] at hs
  exact Subtype.ext (mul_inv_eq_one.mp (h.kernel hs))

theorem Star.factor_mul (h : Star x) (p q : projectiveStabilizer x) :
    factor (p*q) = factor p * factor q :=
  h.scalar_unique (scales_factor (p*q)) ((scales_factor p).mul (scales_factor q))

end Septic.CurveIndex
