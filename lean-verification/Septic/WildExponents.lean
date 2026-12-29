import Septic.WildDifferent
import Septic.WildPole
import Septic.FrobeniusTame

/-! Записка 56. §§3, 6. Показатель дифференты при полюсе порядка один или два. -/
namespace Septic.Wild
open Finset Module Frobenius KaehlerDifferential
open scoped Classical KaehlerDifferential WithZero
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] [IsAlgClosed k]
    [CharP K 17] [CharP L 17] [FiniteDimensional K L] [IsGalois K L]
    (h : CurveField k K) (H : CurveField k L)
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
variable {v : Valuation K ℤᵐ⁰} {w : Valuation L ℤᵐ⁰}
    {d : Derivation k K K} {δ : Derivation k L L} {ω : Ω[K⁄k]}
open scoped IntermediateField
variable {b : K} {z : L}
    (hz : z^17-z = algebraMap K L b) (hg : K⟮z⟯ = ⊤)

private theorem cast_pole {R : Type} [Field R] [CharP R 17] {m : ℤ} (hm : m = -1 ∨ m = -2) :
    (m:R) ≠ 0 := by
  rcases hm with rfl | rfl
  · simp
  rw [Int.cast_neg,neg_ne_zero]
  exact_mod_cast (show (↑(2:ℕ) : R) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff R 17];decide)

omit [Algebra k K] [IsScalarTower k K L] [IsGalois K L] [FiniteDimensional K L] [CharP K 17] in
include H in
theorem different_zero (hw : CurvePlace k w) (hδ : δ (localParameter w) = 1)
    (he : ramIndex v w = 1) :
    placeOrder w (δ (algebraMap K L (localParameter v))) = 0 := by
  have hn : δ ≠ 0 := fun hh => one_ne_zero (hδ.symm.trans (by rw [hh];rfl))
  unfold ramIndex at he
  have ho := tame_order H hw hw.parameter hn
    (show (placeOrder w (algebraMap K L (localParameter v)) : L) ≠ 0 by rw [he];simp)
  rw [he,hδ,order_of_unit w (map_one w)] at ho
  omega

include h H hz hg

theorem different_pole (hv : CurvePlace k v) (hw : CurvePlace k w)
    (ha : AbovePlace v w) (hδ : δ (localParameter w) = 1)
    (hb : placeOrder v b = -1 ∨ placeOrder v b = -2) :
    placeOrder w (δ (algebraMap K L (localParameter v))) = 16 * (1-placeOrder v b) := by
  obtain ⟨he,hz',_⟩ := step_ramified hz hg hv hw ha hb
  obtain ⟨d,hd⟩ := normalized_derivation h (uniformizer_outside k hv.parameter)
  have hn : d ≠ 0 := fun hh => one_ne_zero (hd.symm.trans (by rw [hh];rfl))
  have hn' : δ ≠ 0 := fun hh => one_ne_zero (hδ.symm.trans (by rw [hh];rfl))
  have ho := tame_order h hv hv.parameter hn (x:=b) (cast_pole hb)
  have ho' := tame_order H hw hw.parameter hn' (x:=z) (cast_pole (by rw [hz'];exact hb))
  rw [hd,order_of_unit v (map_one v)] at ho
  rw [hδ,order_of_unit w (map_one w),hz'] at ho'
  have hu : (1:K) • D k K b ≠ 0 := by
    rw [one_smul]
    intro hh
    have hc : d b = 0 := by rw [← Derivation.liftKaehlerDifferential_comp_D d,hh,map_zero]
    rw [hc,placeOrder,map_zero,WithZero.log_zero] at ho
    omega
  have hp := pullback_order h H hv ha hd hδ hu
  rw [Monodromy.push_pure,map_one,one_smul,one_smul,
    Derivation.liftKaehlerDifferential_comp_D,Derivation.liftKaehlerDifferential_comp_D,he] at hp
  have ha' : inclusion k K L b = z^17-z := hz.symm
  rw [ha',map_sub,derivative_power,zero_sub,placeOrder,w.map_neg] at hp
  rw [← placeOrder] at hp
  omega

end Septic.Wild
