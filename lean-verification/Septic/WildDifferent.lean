import Septic.WildSimplePole
import Septic.WildExtension

/-! Записка 56. §2. Показатель дифференты в локальных координатах и порядок обратного образа. -/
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

def SmallDifferent (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] : Prop :=
  ∀ (v : Valuation K ℤᵐ⁰) (w : Valuation L ℤᵐ⁰), CurvePlace k v → CurvePlace k w →
    AbovePlace v w → ∀ δ : Derivation k L L, δ (localParameter w) = 1 →
      placeOrder w (δ (algebraMap K L (localParameter v))) < 2 * ramIndex v w

include H in
theorem jacobian_ne (hv : CurvePlace k v) (hd : δ (localParameter w) = 1) :
    δ (algebraMap K L (localParameter v)) ≠ 0 :=
  derivative_ne H (fun he => one_ne_zero (hd.symm.trans (by rw [he];rfl)))
    (separating_up (uniformizer_outside k hv.parameter))

include h H in
theorem pullback_order (hv : CurvePlace k v) (ha : AbovePlace v w)
    (hd : d (localParameter v) = 1) (hδ : δ (localParameter w) = 1) (hn : ω ≠ 0) :
    placeOrder w (δ.liftKaehlerDifferential (Monodromy.push (inclusion k K L) ω)) =
      ramIndex v w * placeOrder v (d.liftKaehlerDifferential ω) +
        placeOrder w (δ (algebraMap K L (localParameter v))) := by
  have hc : d.liftKaehlerDifferential ω ≠ 0 :=
    (map_ne_zero_iff _ (test_one h hd)).mpr hn
  have he : δ.liftKaehlerDifferential (Monodromy.push (inclusion k K L) ω) =
      algebraMap K L (d.liftKaehlerDifferential ω) * δ (algebraMap K L (localParameter v)) := by
    conv_lhs => rw [normalized_evaluation h hd ω,Monodromy.push_pure,map_smul,
      Derivation.liftKaehlerDifferential_comp_D,smul_eq_mul]
    rfl
  rw [he,order_mul w ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hc)
    (jacobian_ne H hv hδ),ha.order hv hc]

include h H in
theorem descend_regular (hs : SmallDifferent k K L)
    (hp : Holomorphic (Monodromy.push (inclusion k K L) ω)) (he : Exact ω) : Holomorphic ω := by
  by_cases hn : ω = 0
  · rw [hn]
    exact (kernel_mem.mp (kernelSpace k K).zero_mem).1
  intro D v hv
  obtain ⟨w,hw,ha⟩ := extend_place H hv
  obtain ⟨d,hd⟩ := normalized_derivation h (uniformizer_outside k hv.parameter)
  obtain ⟨δ,hδ⟩ := normalized_derivation H (uniformizer_outside k hw.parameter)
  apply exact_pole_order h hv hv.parameter hd he _ D
  have hi := hp δ w hw
  rw [hδ,map_one] at hi
  have ho := order_nonneg w hi
  rw [pullback_order h H hv ha hd hδ hn] at ho
  have hh := hs v w hv hw ha δ hδ
  have hu := ha.pos hv
  by_contra! hlt
  have he' := mul_le_mul_of_nonneg_left (show placeOrder v (d.liftKaehlerDifferential ω) ≤ -2
    from by omega) hu.le
  omega

end Septic.Wild
