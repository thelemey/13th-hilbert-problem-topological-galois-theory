import Septic.InvariantLine
import Mathlib.RingTheory.Trace.Basic

/-! Записка 42, §5. Для конечной башни E ⊆ J ⊆ F достаточно
проверить принадлежность производных элементов E промежуточному полю J.
Усреднение следом даёт дифференцирование J даже без нормальности F/J. -/
namespace Septic
open Module

variable {k E J F : Type} [Field k] [Field E] [Field J] [Field F]
    [Algebra k J] [Algebra k F] [Algebra E J] [Algebra E F] [Algebra J F]
    [IsScalarTower k J F] [IsScalarTower E J F] [CharZero E] [CharZero J]
    [FiniteDimensional E F] [FiniteDimensional J F] {η : Derivation k F F}

theorem restrict_from_base
    (hs : ∀ a : E, η (algebraMap E F a) ∈ Set.range (algebraMap J F)) :
    ∃ δ : Derivation k J J, ExtendsDerivation δ η := by
  let δ : Derivation k J J := (finrank J F : J)⁻¹ •
    (Algebra.trace J F).compDer (η.compAlgebraMap J)
  obtain ⟨d,hd,_⟩ := unique_extension (M := F) δ
  suffices d = η from ⟨δ,this ▸ hd⟩
  apply Derivation.ext
  intro x
  rw [← sub_eq_zero,← Derivation.sub_apply]
  apply kills_algebraic (E := E) _ _ (Algebra.IsAlgebraic.isAlgebraic x)
  intro a
  obtain ⟨z,hz⟩ := hs a
  rw [Derivation.sub_apply,IsScalarTower.algebraMap_apply E J F,hd _,sub_eq_zero]
  change algebraMap J F ((finrank J F : J)⁻¹ * Algebra.trace J F
    (η (algebraMap J F (algebraMap E J a)))) = _
  rw [← IsScalarTower.algebraMap_apply E J F,← hz,Algebra.trace_algebraMap,nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr finrank_pos.ne')]

end Septic
