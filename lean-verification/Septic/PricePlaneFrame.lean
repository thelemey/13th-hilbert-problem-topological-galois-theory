import Mathlib.Tactic.FinCases
import Septic.PricePlaneTwist
import Septic.PricePlaneChart
import Septic.PriceSimpleValues

/-! Записка 58. §§3–4. Циклическая перестановка координат и полуповорот разделяют орбиту. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
open scoped Classical TensorProduct
variable {k M P G : Type} [Field k] [Field M] [Field P] [Algebra k M] [Algebra k P]
    [Group G] {E L : IntermediateField k M} {π : (M ≃ₐ[E] M) → G}
    {ρ : G →* (P ≃ₐ[k] P)} {j : P →ₐ[k] M} {d : ℕ}
namespace Plane
variable {R : G →* Module.End k (Space k)} {a b : Space k →ₗ[k] P} {u : Space k →ₗ[k] M}
variable {r : ℕ} {c : k} {w : Space k →ₗ[k] M}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

structure Frame (R : G →* Module.End k (Space k)) : Prop where
  cycle : ∃ g, R g (e k 0) = e k 1 ∧ R g (e k 1) = e k 2
  flip : ∃ g, R g (e k 0) = e k 0 ∧ R g (e k 1) = -e k 1

theorem coordinates (v : Space k) :
    v = v 0 • e k 0 + v 1 • e k 1 + v 2 • e k 2 := by
  funext i
  fin_cases i <;> simp [e,Pi.single_apply]

theorem nonzero (hf : Frame R) (hn : u ≠ 0)
    (ht : ∀ g, ∃ σ : M ≃ₐ[E] M, ∀ v, σ (u v) = u (R g v)) :
    u (e k 0) ≠ 0 ∧ u (e k 1) ≠ 0 := by
  obtain ⟨g,hg,hg'⟩ := hf.cycle
  obtain ⟨σ,hσ⟩ := ht g
  have he := hσ (e k 0)
  rw [hg] at he
  have hh := hσ (e k 1)
  rw [hg'] at hh
  have hx : u (e k 0) ≠ 0 := by
    intro hz
    rw [hz,map_zero] at he
    rw [← he,map_zero] at hh
    apply hn
    apply LinearMap.ext
    intro v
    rw [coordinates v,map_add,map_add,map_smul,map_smul,map_smul,hz,← he,← hh]
    simp
  exact ⟨hx,he ▸ (map_ne_zero_iff σ σ.injective).mpr hx⟩

theorem all_ratios (hr : 0 < r) (hh : value r c u = 0) (hx : u (e k 0) ≠ 0) :
    ∃ L : IntermediateField k M, Algebra.trdeg k L ≤ 1 ∧ ∀ v w, u v / u w ∈ L := by
  obtain ⟨L,hy,hz,ht⟩ := chart_field hr (c:=c) (affine_chart hx hh)
  have he (v : Space k) : u v / u (e k 0) ∈ L := by
    rw [show u v = v 0 • u (e k 0) + v 1 • u (e k 1) + v 2 • u (e k 2) from by
      conv_lhs => rw [coordinates v]
      rw [map_add,map_add,map_smul,map_smul,map_smul]]
    simp only [add_div,Algebra.smul_def,mul_div_assoc,div_self hx,mul_one]
    exact L.add_mem (L.add_mem (L.algebraMap_mem _) (L.mul_mem (L.algebraMap_mem _) hy))
      (L.mul_mem (L.algebraMap_mem _) hz)
  refine ⟨L,ht,fun v w => ?_⟩
  have hd := L.div_mem (he v) (he w)
  rwa [div_div_div_cancel_right₀ hx] at hd

theorem ratio_moves [CharZero M] (hf : Frame R) (hx : u (e k 0) ≠ 0)
    (hy : u (e k 1) ≠ 0) :
    ∃ g, u (R g (e k 1)) / u (R g (e k 0)) ≠ u (R 1 (e k 1)) / u (R 1 (e k 0)) := by
  obtain ⟨g,hg,he⟩ := hf.flip
  refine ⟨g,?_⟩
  rw [hg,he,map_neg,neg_div,map_one,Module.End.one_apply,Module.End.one_apply]
  intro hh
  have ht := neg_eq_iff_add_eq_zero.mp hh
  rw [← two_mul] at ht
  exact mul_ne_zero (by norm_num) (div_ne_zero hy hx) ht

end Plane

end Septic.Price
