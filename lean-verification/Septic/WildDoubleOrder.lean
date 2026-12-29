import Septic.WildDoublePole

/-! Записка 56. §6. При правой части t² форма dt получает нуль порядка 14 над каждым простым полюсом t. -/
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
variable {t : K} {z : L} (ht : SimplePoles k t)
    (hz : z^17-z = algebraMap K L (t^2)) (hg : K⟮z⟯ = ⊤)

omit [IsAlgClosed k] [CharP K 17] [CharP L 17] [FiniteDimensional K L] [IsGalois K L] in
theorem pull_dt (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] (t : K) :
    Monodromy.push (inclusion k K L) (D k K t) = D k L (algebraMap K L t) := by
  simpa only [one_smul,map_one] using Monodromy.push_pure (inclusion k K L) 1 t

include h H ht hz hg

theorem double_order (hv : CurvePlace k v) (hw : CurvePlace k w)
    (ha : AbovePlace v w) (hp : 1 < v t) (hδ : δ (localParameter w) = 1) :
    ramIndex v w = 17 ∧ placeOrder w (δ (algebraMap K L (localParameter v))) = 48 ∧
    placeOrder w (δ (algebraMap K L t)) = 14 := by
  have hn : t ≠ 0 := by rintro rfl;simp at hp
  have hb : placeOrder v (t^2) = -2 := by
    rw [order_square v hn,ht.simple v hv hp]
    decide
  have he := (step_ramified hz hg hv hw ha (Or.inr hb)).1
  have hd := different_pole h H hz hg hv hw ha hδ (Or.inr hb)
  rw [hb] at hd
  obtain ⟨d,hd'⟩ := normalized_derivation h (uniformizer_outside k hv.parameter)
  have ho := pullback_order h H hv ha hd' hδ (nonregular h ht).2.1
  rw [pull_dt,Derivation.liftKaehlerDifferential_comp_D,Derivation.liftKaehlerDifferential_comp_D,
    he,simple_pole_order h hv (ht.simple v hv hp) hd',hd] at ho
  exact ⟨he,hd,ho⟩

theorem double_regular : Holomorphic (D k L (algebraMap K L t)) := by
  intro D' w hw
  rw [Derivation.liftKaehlerDifferential_comp_D]
  rcases le_or_gt (w (algebraMap K L t)) 1 with hp|hp
  · exact local_bound H hw hw.parameter D' hp
  obtain ⟨v,hv,ha,hv'⟩ := ht.below h hw hp
  obtain ⟨δ,hδ⟩ := normalized_derivation H (uniformizer_outside k hw.parameter)
  have ho := (double_order h H ht hz hg hv hw ha hv' hδ).2.2
  have hu : w (δ (algebraMap K L t)) ≤ 1 := by
    by_contra! hh
    have := order_of_pole w hh
    omega
  have he := normalized_evaluation H hδ (D k L (algebraMap K L t))
  have hh := congrArg D'.liftKaehlerDifferential he
  rw [map_smul,Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D,Derivation.liftKaehlerDifferential_comp_D,
    smul_eq_mul] at hh
  rw [hh]
  exact val_mul_bound hu le_rfl

end Septic.Wild
