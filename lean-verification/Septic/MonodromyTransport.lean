import Septic.MonodromyCommon
import Septic.TrivialWeight

/-! Записка 53. Перенос равенства форм в модуле Кэлера. Действие на поле совпадения. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}
open KaehlerDifferential
open scoped KaehlerDifferential
variable {t : M}
variable {E : IntermediateField k M}
    {π : A7 ≃* (M ≃ₐ[E] M)} {z : E}

theorem carry {Y : Type} [Field Y] [Algebra k Y] (τ : X →ₐ[k] Y)
    {p q r t : X} (he : p • D k X r = q • D k X t) :
    τ p • D k Y (τ r) = τ q • D k Y (τ t) := by
  letI : Algebra X Y := τ.toRingHom.toAlgebra
  letI : IsScalarTower k X Y := IsScalarTower.of_algebraMap_eq fun c => (τ.commutes c).symm
  have hh := congrArg (KaehlerDifferential.map k k X Y) he
  rw [map_smul,map_smul,map_D,map_D,← IsScalarTower.algebraMap_smul Y p,
    ← IsScalarTower.algebraMap_smul Y q] at hh
  exact hh

def Compatible (π : A7 ≃* (M ≃ₐ[E] M)) (u v : M →ₐ[k] X) : Prop :=
  ∀ g, ∃ τ : X ≃ₐ[k] X, (∀ a, τ (u a) = u (π g a)) ∧ ∀ a, τ (v a) = v (π g a)

theorem Compatible.stable (hp : Compatible π u v) (g : A7) (x : M) (hx : x ∈ agreement u v) :
    π g x ∈ agreement u v := by
  obtain ⟨τ,h₁,h₂⟩ := hp g
  change u x = v x at hx
  change u (π g x) = v (π g x)
  rw [← h₁,← h₂,hx]

theorem Compatible.common (hp : Compatible π u v) (g : A7) (hz : d z.val = 1)
    (he : pull d u z.val a = pull d v z.val a) :
    pull d u z.val (π g a) = pull d v z.val (π g a) := by
  obtain ⟨τ,h₁,h₂⟩ := hp g
  simp only [pull,hz,div_one] at he ⊢
  have hh := carry τ.toAlgHom he
  have hfix : π g z.val = z.val := (π g).commutes z
  simp only [AlgEquiv.coe_algHom,h₁,h₂,hfix] at hh
  exact hh

theorem fixed_of_ratios (π : A7 ≃* (M ≃ₐ[E] M)) (ha : a ≠ 0)
    (hf : ∀ g r : A7, π g (π r a/a) = π r a/a) (g : A7) : π g a = a := by
  let χ (r : A7) := π r a/a
  have hi : χ 1 = 1 := by simp [χ,ha]
  have hm (r t) : χ (r*t) = χ r * χ t := by
    have hh := hf r t
    rw [map_div₀] at hh
    unfold χ
    rw [map_mul,AlgEquiv.mul_apply,← hh,mul_comm,div_mul_div_cancel₀ ((map_ne_zero (π r)).mpr ha)]
  exact (div_eq_one_iff_eq ha).mp (Descent.weight_one χ hi hm g)

end Septic.Monodromy
