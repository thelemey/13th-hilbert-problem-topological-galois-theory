import Septic.CostDiagonal

/-! Записка 60. §2. Поле инвариантов во вложении и сопряжённые элементы поля полного накрытия. -/
namespace Septic.Cost
open Torus Descent Finset IntermediateField
open scoped Classical IntermediateField
variable {A : Type} [CommGroup A] [Finite A] {G : Type} [Group G] [Finite G]
    {k Ω P : Type} [Field k] [Field Ω] [Field P] [Algebra k Ω] [Algebra k P]
    {K E F : IntermediateField k Ω} {u : List ℕ}
    {n : ℕ} {x : Fin n → P} {j : P →ₐ[k] Ω} {τ : A →* (P ≃ₐ[k] P)}
    {ρ : G →* (P ≃ₐ[k] P)} {φ : A →* G}

open Polynomial

def base (ρ : G →* (P ≃ₐ[k] P)) (j : P →ₐ[k] Ω) : IntermediateField k Ω :=
  (fixedField ρ.range).map j

omit [Finite G] in
theorem base_le (ρ : G →* (P ≃ₐ[k] P)) (j : P →ₐ[k] Ω) : base ρ j ≤ j.fieldRange :=
  by rintro _ ⟨b,_,rfl⟩;exact ⟨b,rfl⟩

omit [Finite G] in
theorem fixes_base (g : G) (a : P) (h : j a ∈ base ρ j) : ρ g a = a := by
  obtain ⟨b,hb,hb'⟩ := h
  rw [← j.injective hb']
  exact (mem_fixedField_iff _ _).mp hb _ ⟨g,rfl⟩

theorem full_normal (s : Ω ≃ₐ[base ρ j] Ω) (b : P) : ∃ g, s (j b) = j (ρ g b) := by
  letI := Fintype.ofFinite G
  let z (g : G) := ρ g b
  let Q := pointsPolynomial univ z
  have hc (i) : Q.coeff i ∈ fixedField ρ.range := by
    apply (mem_fixedField_iff _ _).mpr
    rintro _ ⟨g,rfl⟩
    exact points_invariant (ρ g).toRingEquiv.toRingHom (Equiv.mulLeft g)
      (fun a => show ρ g (ρ a b) = ρ (g*a) b by rw [map_mul,AlgEquiv.mul_apply]) i
  let f := s.toRingEquiv.toRingHom.comp j.toRingHom
  have he : pointsPolynomial univ (f ∘ z) = pointsPolynomial univ (j ∘ z) := by
    rw [← points_map,← show Q.map j.toRingHom = pointsPolynomial univ (j ∘ z) from points_map _ z]
    ext i
    rw [coeff_map,coeff_map]
    exact s.commutes (⟨j (Q.coeff i),Q.coeff i,hc i,rfl⟩ : base ρ j)
  have hz : (pointsPolynomial univ (j ∘ z)).eval (s (j b)) = 0 := by
    rw [← he,pointsPolynomial,eval_prod]
    apply prod_eq_zero (mem_univ (1:G))
    have h₁ : z 1 = b := by rw [show z 1 = ρ 1 b from rfl,map_one];rfl
    rw [eval_sub,eval_X,eval_C,Function.comp_apply,h₁]
    exact sub_self _
  simpa only [pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C,prod_eq_zero_iff,mem_univ,
    true_and,sub_eq_zero,Function.comp_apply,z] using hz

end Septic.Cost
