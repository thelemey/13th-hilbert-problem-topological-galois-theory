import Septic.WildTwistKernel
import Septic.WildDescent

/-! Записка 56. §3. Перенос всей системы и эквивалентность исчезновения инвариантов при скручивании. -/
namespace Septic.Wild
open Finset Module Frobenius KaehlerDifferential
open scoped Classical WithZero KaehlerDifferential
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    (e : L ≃+* K) (θ : k ≃+* k)
    (he : ∀ a, e (algebraMap k L a) = algebraMap k K (θ a))
variable [CharP L 17] [CharP K 17] [IsAlgClosed k]
    (h : CurveField k K) (H : CurveField k L)
    {T : Ω[L⁄k] →+ Ω[K⁄k]} (ht : ∀ x y : L, T (x • D k L y) = e x • D k K (e y))
variable (σ : A7 →* (K ≃ₐ[k] K)) (τ : A7 →* (L ≃ₐ[k] L))
    (ha : ∀ g x, e (τ g x) = σ g (e x))

include H ha

omit [CharP K 17] in
include ht in
theorem twist_action (g : A7) (ω : Ω[L⁄k]) :
    T (Monodromy.action (τ g) ω) = Monodromy.action (σ g) (T ω) := by
  obtain ⟨t,hu⟩ := has_coordinate H
  obtain ⟨d,hd⟩ := normalized_derivation H hu
  change T (Monodromy.push (τ g).toAlgHom ω) = Monodromy.push (σ g).toAlgHom (T ω)
  rw [normalized_evaluation H hd ω,Monodromy.push_pure,ht,ht,Monodromy.push_pure]
  simp only [AlgEquiv.coe_algHom,ha]

include he h

include ht in
theorem twist_system {W : Forms k L} (hw : System τ W) :
    System σ (fun i j => T (W i j)) := by
  refine ⟨fun i => by rw [hw.diag,map_zero],fun i j => by rw [hw.skew,map_neg],?_,?_,
    fun i j => twist_regular e θ he h H ht (hw.regular i j),
    fun i j => twist_exact e ht (hw.exactForm i j)⟩
  · intro i
    rw [← map_sum,hw.rows,map_zero]
  · intro g i j
    rw [← twist_action e H ht σ τ ha,hw.equiv]

theorem twist_vanishes (hv : Vanishes σ) : Vanishes τ := by
  obtain ⟨T,ht⟩ := twist_map e θ he H
  obtain ⟨S,hs⟩ := twist_map e.symm θ.symm (twist_symm e θ he) h
  have hi := (twist_inverse e H ht hs).injective
  intro W hw
  have hh := hv _ (twist_system e θ he h H ht σ τ ha hw)
  funext i j
  apply hi
  change T (W i j) = T 0
  rw [map_zero]
  exact congrFun (congrFun hh i) j

theorem twist_invariants : invariantSpace h σ = ⊥ ↔ invariantSpace H τ = ⊥ := by
  rw [invariant_vanishes,invariant_vanishes]
  refine ⟨twist_vanishes e θ he h H σ τ ha,
    twist_vanishes e.symm θ.symm (twist_symm e θ he) H h τ σ ?_⟩
  intro g x
  rw [RingEquiv.symm_apply_eq,ha,e.apply_symm_apply]

end Septic.Wild
