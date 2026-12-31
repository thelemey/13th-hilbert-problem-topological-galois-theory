import Septic.CurveIndexMultiplierDegree
import Septic.CurveIndexMultiplierSix

/-! Записка 04. §2, лемма 3. Достаточна факториальность модели основания семилистного накрытия. -/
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

theorem HasMultiplier.seven_cover [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    [UniqueFactorizationMonoid R] [IsGalois E L] [FiniteDimensional E L]
    (e : G ≃* A7) (ha : HasMultiplier A c)
    (hθ : ∀ g a, σ g (algebraMap R E a) = algebraMap R E (θ g a))
    (hr : ∀ b : Rˣ, ∃ t : kˣ, algebraMap k R (t : k) = (b : R))
    (hτ : ∀ g a, τ g (algebraMap E L a) = algebraMap E L (σ g a))
    (hL : Module.finrank E L ∣ 7)
    {P : Type} [Field P] [Algebra k P] {η : G →* (P ≃ₐ[k] P)}
    (j : P →ₐ[k] L) (hj : ∀ g p, τ g (j p) = j (η g p))
    {w : P ⊗[k] V} {s : G → P} (hw : w ≠ 0)
    (hs : ∀ g, tensorAction η A g w = s g • w) : Linearizes A := by
  letI : Finite G := Finite.of_injective _ e.injective
  have hn (g) : j (s g) ≠ 0 := by
    apply (map_ne_zero_iff j j.injective).mpr
    intro hz
    have hh := hs g
    rw [hz,zero_smul] at hh
    let T := TensorProduct.congr (η g).toLinearEquiv (A g)
    exact hw (T.map_eq_zero_iff.mp hh)
  have he (g h) : j (s g) * τ g (j (s h)) = algebraMap k L (c g h) * j (s (g*h)) := by
    rw [hj,← map_mul,ha.on_line hw hs,map_mul,j.commutes]
  have hu := factorial_transfer (b:=j ∘ s) hθ hr hτ he hn
  obtain ⟨n,hn'⟩ := hL
  have h₇ : MultiplierKilled c 7 := hn'.symm ▸ hu.mul_right n
  exact ha.lift ((ha.six e).gcd h₇)

end Septic.CurveIndex
