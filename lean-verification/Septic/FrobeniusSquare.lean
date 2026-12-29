import Septic.FrobeniusAugmentation
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! Записка 54. §6. Внешний квадрат гиперплоскости и порождение тензорного произведения простыми бивекторами. -/
namespace Septic.Frobenius
open Finset Module
open scoped Classical
variable {k : Type} [Field k]
open scoped TensorProduct
variable {E : Type} [AddCommGroup E] [Module k E]

noncomputable abbrev V (k : Type) [Field k] := ↥(⋀[k]^2 (U k))

noncomputable def biv (u v : U k) : V k := exteriorPower.ιMulti k 2 ![u,v]

theorem biv_swap (u v : U k) : biv v u = -biv u v := by
  have he : ![v,u] = ![u,v] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext i
    fin_cases i <;> rfl
  unfold biv
  rw [he]
  exact AlternatingMap.map_swap _ _ (by decide)

noncomputable def bivLeft (v : U k) : U k →ₗ[k] V k where
  toFun u := biv u v
  map_add' u w := AlternatingMap.map_vecCons_add (exteriorPower.ιMulti k 2) ![v] u w
  map_smul' c u := AlternatingMap.map_vecCons_smul (exteriorPower.ιMulti k 2) ![v] c u

noncomputable def bivRight (u : U k) : U k →ₗ[k] V k := -bivLeft u

theorem bivRight_apply (u v : U k) : bivRight u v = biv u v := by
  change -biv v u = _
  rw [biv_swap,neg_neg]

theorem tensor_induction {P : E ⊗[k] V k → Prop} (t : E ⊗[k] V k)
    (hz : P 0) (hp : ∀ (a : E) (u v : U k), P (a ⊗ₜ[k] biv u v))
    (ha : ∀ x y, P x → P y → P (x+y)) : P t := by
  refine TensorProduct.induction_on t hz ?_ ha
  intro a w
  have hw : w ∈ Submodule.span k (Set.range (exteriorPower.ιMulti k 2 (M:=U k))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  suffices ∀ b : E, P (b ⊗ₜ[k] w) from this a
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨f,rfl⟩ b
    have he : f = ![f 0,f 1] := by funext i; fin_cases i <;> rfl
    rw [he]
    exact hp b _ _
  · intro b
    rw [TensorProduct.tmul_zero]
    exact hz
  · intro u v _ _ hu hv b
    rw [TensorProduct.tmul_add]
    exact ha _ _ (hu b) (hv b)
  · intro c v _ hv b
    rw [← TensorProduct.smul_tmul]
    exact hv _

end Septic.Frobenius
