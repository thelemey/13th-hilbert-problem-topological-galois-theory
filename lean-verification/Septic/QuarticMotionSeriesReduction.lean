import Septic.QuarticMotionSeriesRing

/-! Записка 62. §9. Вложение поля вычетов через отношение начальных форм. -/
namespace Septic.QuarticMotion
open MvPowerSeries Finset
open scoped Classical ENat
variable {k : Type} [Field k] {p q : ℕ} {f g : MvPowerSeries (Fin 3) k}
variable {P : Type} [Field P] [Algebra k P] {φ : MvPolynomial (Fin 3) k →ₐ[k] P}
variable {x y : LocalFrac k} {a b : P}
open IsLocalRing
namespace GeneralChart
variable (h : GeneralChart φ)

theorem has_value (z : h.localOrder) : ∃ t, SeriesValue φ z.val t := z.property

noncomputable def localEval : h.localOrder →+* P where
  toFun z := (h.has_value z).choose
  map_zero' := (h.has_value 0).choose_spec.unique (SeriesValue.zero _)
  map_one' := (h.has_value 1).choose_spec.unique (SeriesValue.one _)
  map_add' u v := (h.has_value (u+v)).choose_spec.unique
    ((h.has_value u).choose_spec.add (h.has_value v).choose_spec)
  map_mul' u v := (h.has_value (u*v)).choose_spec.unique
    ((h.has_value u).choose_spec.mul (h.has_value v).choose_spec)

theorem local_eval_spec (z : h.localOrder) : SeriesValue φ z.val (h.localEval z) :=
  (h.has_value z).choose_spec

instance local_eval_local : IsLocalHom h.localEval := by
  constructor
  intro u hu
  have hn := isUnit_iff_ne_zero.mp hu
  have he := h.local_eval_spec u
  have hz : u.val ≠ 0 := by
    intro hh
    rw [hh] at he
    exact hn (he.unique (SeriesValue.zero _))
  exact isUnit_iff_exists_inv.mpr
    ⟨⟨u.val⁻¹,_,he.inv hn⟩,Subtype.ext (mul_inv_cancel₀ hz)⟩

noncomputable def onResidue : Resid h.localOrder →+* P :=
  ResidueField.lift h.localEval

theorem on_residue_iff {t : Resid h.localOrder} (ht : Reduces h.localOrder x t) :
    h.onResidue t = a ↔ SeriesValue φ x a := by
  obtain ⟨z,rfl,rfl⟩ := ht
  change h.localEval z = a ↔ SeriesValue φ z.val a
  exact ⟨fun he => he ▸ h.local_eval_spec z,(h.local_eval_spec z).unique⟩

theorem residue_exists (hv : SeriesValue φ x a) :
    ∃ t, Reduces h.localOrder x t ∧ h.onResidue t = a := by
  let z : h.localOrder := ⟨x,a,hv⟩
  exact ⟨residue _ z,⟨z,rfl,rfl⟩,(h.local_eval_spec z).unique hv⟩

end GeneralChart

end Septic.QuarticMotion
