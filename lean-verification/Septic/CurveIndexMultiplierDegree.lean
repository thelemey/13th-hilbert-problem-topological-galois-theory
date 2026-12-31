import Septic.CurveIndexMultiplierFactorial
import Septic.CurveIndexMultiplierConjugate

/-! Записка 04. §2, лемма 3. Снятие множителя в степени покрытия над факториальной моделью. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {A : G → V ≃ₗ[k] V} {c : G → G → kˣ} {h : G} {v : V} {t : kˣ} {m n : ℕ}
open scoped TensorProduct
variable {E : Type} [Field E] [Algebra k E] {σ : G →* (E ≃ₐ[k] E)}
    {z : E ⊗[k] V}
variable {R : Type} [CommRing R] [IsDomain R] [Algebra k R] [Algebra R E]
    [IsScalarTower k R E] [IsFractionRing R E] {u : G → E} {θ : G → R ≃+* R}
variable {L : Type} [Field L] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    {τ : G →* (L ≃ₐ[k] L)} {b : G → L}

theorem factorial_transfer [Finite G] [UniqueFactorizationMonoid R]
    [IsGalois E L] [FiniteDimensional E L]
    (hθ : ∀ g a, σ g (algebraMap R E a) = algebraMap R E (θ g a))
    (hr : ∀ b : Rˣ, ∃ t : kˣ, algebraMap k R (t : k) = (b : R))
    (hτ : ∀ g a, τ g (algebraMap E L a) = algebraMap E L (σ g a))
    (hb : ∀ g h, b g * τ g (b h) = algebraMap k L (c g h) * b (g*h)) (hn : ∀ g, b g ≠ 0) :
    MultiplierKilled c (Module.finrank E L) := by
  let c' (g h) := c g h ^ Module.finrank E L
  let u (g) := Algebra.norm E (b g)
  have hu (g h) : u g * σ g (u h) = algebraMap k E (c' g h) * u (g*h) := by
    unfold u c'
    rw [conjugate_norm (hτ g),← map_mul,hb,map_mul,
      IsScalarTower.algebraMap_apply k E L,Algebra.norm_algebraMap,Units.val_pow_eq_pow_val,map_pow]
  obtain ⟨a,ha⟩ := factorial_kills hθ hr hu (fun g => Algebra.norm_ne_zero_iff.mpr (hn g))
  exact ⟨a,fun g s => by simpa only [pow_one] using ha g s⟩

end Septic.CurveIndex
