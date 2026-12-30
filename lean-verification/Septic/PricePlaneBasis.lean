import Septic.PriceImageScale

/-! Записка 58. §3. Явная прямая в скрученной плоскости через независимость автоморфизмов. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
open scoped Classical TensorProduct
variable {k M P G : Type} [Field k] [Field M] [Field P] [Algebra k M] [Algebra k P]
    [Group G] {E L : IntermediateField k M} {π : (M ≃ₐ[E] M) → G}
    {ρ : G →* (P ≃ₐ[k] P)} {j : P →ₐ[k] M} {d : ℕ}
namespace Plane
abbrev Space (k : Type) := Fin 3 → k
variable {R : G →* Module.End k (Space k)} {a b : Space k →ₗ[k] P} {u : Space k →ₗ[k] M}

def e (k : Type) [Field k] (i : Fin 3) : Space k := Pi.single i 1

def Compatible (ρ : G →* (P ≃ₐ[k] P)) (R : G →* Module.End k (Space k))
    (a : Space k →ₗ[k] P) : Prop :=
  ∀ g v, ρ g (a v) = a (R g v)

section
variable [Fintype G]

noncomputable def average (ρ : G →* (P ≃ₐ[k] P)) (R : G →* Module.End k (Space k))
    (i : Fin 3) (x : P) : Space k →ₗ[k] P where
  toFun v := ∑ g, algebraMap k P (R g⁻¹ v i) * ρ g x
  map_add' := by
    intro v w
    simp only [map_add,Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' := by
    intro c v
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,map_mul,RingHom.id_apply]
    rw [Algebra.smul_def,mul_sum]
    simp only [mul_assoc]

theorem average_compatible (ρ : G →* (P ≃ₐ[k] P)) (R : G →* Module.End k (Space k))
    (i : Fin 3) (x : P) : Compatible ρ R (average ρ R i x) := by
  intro g v
  change ρ g (∑ h, algebraMap k P (R h⁻¹ v i) * ρ h x) =
    ∑ h, algebraMap k P (R h⁻¹ (R g v) i) * ρ h x
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => ?_)
  rw [map_mul,AlgEquiv.commutes,Equiv.coe_mulLeft,mul_inv_rev,← Module.End.mul_apply,
    ← map_mul,inv_mul_cancel_right,map_mul,AlgEquiv.mul_apply]

end

theorem basis_pair [Finite G] (hi : Function.Injective ρ) (R : G →* Module.End k (Space k)) :
    ∃ a b, Compatible ρ R a ∧ Compatible ρ R b ∧
      a (e k 0) * b (e k 1) ≠ a (e k 1) * b (e k 0) := by
  letI := Fintype.ofFinite G
  let c (g : G) := algebraMap k P (R g⁻¹ (e k 0) 0)
  have hc : c 1 ≠ 0 := by simp [c,e]
  obtain ⟨x,hx⟩ := ImageSeries.weighted_average hi hc
  let a := average ρ R 0 x
  have ha : a (e k 0) ≠ 0 := hx
  let d (g : G) := a (e k 0) * algebraMap k P (R g⁻¹ (e k 1) 1) -
      a (e k 1) * algebraMap k P (R g⁻¹ (e k 0) 1)
  have hd : d 1 ≠ 0 := by
    simp only [d,inv_one,map_one,Module.End.one_apply]
    have h₀ : e k 0 1 = 0 := by simp [e]
    have h₁ : e k 1 1 = 1 := by simp [e]
    rwa [h₀,h₁,map_one,map_zero,mul_one,mul_zero,sub_zero]
  obtain ⟨y,hy⟩ := ImageSeries.weighted_average hi hd
  refine ⟨a,average ρ R 1 y,average_compatible _ _ _ _,average_compatible _ _ _ _,?_⟩
  apply sub_ne_zero.mp
  simpa only [average,LinearMap.coe_mk,AddHom.coe_mk,mul_sum,← sum_sub_distrib,
    d,sub_mul,mul_assoc] using hy

end Plane

end Septic.Price
