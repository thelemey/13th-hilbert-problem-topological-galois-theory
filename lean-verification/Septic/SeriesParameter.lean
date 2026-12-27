import Septic.LocalTransposition
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing

/-! Поле дробей кольца формальных рядов. Инволюция фиксирует
трансцендентный параметр t = 1/s² и поле k(t). -/
namespace Septic.Curve
open PowerSeries IntermediateField
open scoped IntermediateField

variable {k F : Type} [Field k] [Field F] [Algebra k F] [Algebra k⟦X⟧ F]
    [IsScalarTower k k⟦X⟧ F] [IsFractionRing k⟦X⟧ F]

noncomputable def parameter (k F : Type) [Field k] [Field F] [Algebra k⟦X⟧ F] : F :=
  ((algebraMap k⟦X⟧ F X)^2)⁻¹

theorem parameter_transcendental (k F : Type) [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] [Algebra k⟦X⟧ F] [IsScalarTower k k⟦X⟧ F] [IsFractionRing k⟦X⟧ F] :
    Transcendental k (parameter k F) := by
  intro he
  have ha := IsAlgebraic.of_pow (by decide : 0 < 2) (IsAlgebraic.inv_iff.mp he)
  have hm := mem_algebraicClosure_iff.mpr ha
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k F)] at hm
  obtain ⟨a,ha⟩ := mem_bot.mp hm
  rw [IsScalarTower.algebraMap_apply k k⟦X⟧ F] at ha
  have hc := IsFractionRing.injective k⟦X⟧ F ha
  have hh := congrArg (coeff 1) hc
  simp at hh

theorem flip_constants (a : k) : evalNegHom (C a) = C a := by
  ext i
  simp only [evalNegHom,coeff_rescale,coeff_C]
  split <;> simp_all

theorem fraction_flip (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra k⟦X⟧ F]
    [IsScalarTower k k⟦X⟧ F] [IsFractionRing k⟦X⟧ F] :
    ∃ σ : F ≃ₐ[k⟮parameter k F⟯] F, ∀ b : k⟦X⟧,
      σ (algebraMap k⟦X⟧ F b) = algebraMap k⟦X⟧ F (evalNegHom b) := by
  let e : k⟦X⟧ ≃+* k⟦X⟧ := RingEquiv.ofBijective evalNegHom
    (Function.Involutive.bijective flip_involutive)
  let f : F ≃+* F := IsFractionRing.ringEquivOfRingEquiv e
  have hf (b : k⟦X⟧) : f (algebraMap k⟦X⟧ F b) = algebraMap k⟦X⟧ F (evalNegHom b) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap e b
  have hc (a : k) : f (algebraMap k F a) = algebraMap k F a := by
    rw [IsScalarTower.algebraMap_apply k k⟦X⟧ F,hf,PowerSeries.algebraMap_eq,flip_constants]
  let g : F ≃ₐ[k] F := AlgEquiv.ofRingEquiv (f := f) hc
  let j := k⟮parameter k F⟯.val
  have he : g.toAlgHom.comp j = j := by
    apply adjoin_algHom_ext k
    rintro u (rfl : u = parameter k F)
    change f (parameter k F) = _
    unfold parameter
    rw [map_inv₀,map_pow,hf,evalNegHom_X,map_neg,neg_sq]
    rfl
  exact ⟨AlgEquiv.ofRingEquiv (f := f) (fun u => DFunLike.congr_fun he u),hf⟩

end Septic.Curve
