import Septic.NinetyRecoverSeparator
import Septic.NinetyRecoverDescent

/-! Записка 52. §8. Поле, содержащее семь меток, содержит всю базу сжатия при выборе разделяющей функции. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {K Y : IntermediateField k Ω}

variable {B D N : Type} [Field B] [Field D] [Field N] [Algebra B D] [Algebra D N]
    [Algebra B Ω] [Algebra D Ω] [IsScalarTower B D Ω] {q : B} {w : Label → N}

theorem recovered_base [IsAlgClosed Ω] [CharZero Ω] [Algebra.IsAlgebraic K Ω]
    (hs : Separates K q) (hr : Recovers K (algebraMap B D q) w)
    (j : N →ₐ[D] Ω) (h : K ≤ Y) (hy : ∀ a, j (w a) ∈ Y) :
    ∀ a : B, algebraMap B Ω a ∈ Y := by
  letI : Algebra K Y := (inclusion h).toAlgebra
  letI : IsScalarTower K Y Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra.IsAlgebraic Y Ω := ⟨fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R:=K) x).tower_top Y⟩
  letI : IsAlgClosure Y Ω := ⟨inferInstance,inferInstance⟩
  letI : IsGalois Y Ω := ⟨⟩
  intro a
  have hh : algebraMap B Ω a ∈ (⊥ : IntermediateField Y Ω) := by
    rw [← InfiniteGalois.fixedField_bot,mem_fixedField_iff]
    intro η _
    let σ := η.restrictScalars K
    have hu := hr j σ (fun i => η.commutes (⟨_,hy i⟩ : Y))
    rw [← IsScalarTower.algebraMap_apply B D Ω] at hu
    exact hs σ hu a
  obtain ⟨y,hy⟩ := mem_bot.mp hh
  rw [← hy]
  exact y.property

end Septic.Ninety
