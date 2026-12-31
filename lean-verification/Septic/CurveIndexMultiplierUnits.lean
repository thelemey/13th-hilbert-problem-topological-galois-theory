import Septic.CurveIndexMultiplierTransport
import Septic.CurveIndexMultiplierCompare

/-! Записка 04. §2, лемма 3. Сравнение примитивных координат орбиты даёт скаляры над константами. -/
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

theorem primitive_compare [Fintype G] [NormalizedGCDMonoid R]
    (hθ : ∀ g a, σ g (algebraMap R E a) = algebraMap R E (θ g a))
    (hr : ∀ b : Rˣ, ∃ t : kˣ, algebraMap k R (t : k) = (b : R))
    (hu : ∀ g h, u g * σ g (u h) = algebraMap k E (c g h) * u (g*h))
    {d : E} (hd : d ≠ 0) {x : G → R} (hx : PrimitiveValues x)
    (he : ∀ i, u i = d * algebraMap R E (x i)) (g : G) :
    ∃ a : kˣ, u g * σ g d / d = algebraMap k E (a : k) := by
  let y (i) := algebraMap k R (c g i) * x (g*i)
  have hy : PrimitiveValues y :=
    hx.reorder (Equiv.mulLeft g) (fun i => algebraMap k R (c g i))
      (fun i => (c g i).isUnit.map (algebraMap k R))
  have hs (i) : u g * σ g d / d * algebraMap R E ((θ g ∘ x) i) = algebraMap R E (y i) := by
    have hh := hu g i
    rw [he i,he (g*i),map_mul,hθ,← mul_assoc,← mul_assoc,mul_right_comm _ d] at hh
    rw [div_mul_eq_mul_div,div_eq_iff hd,Function.comp_apply,hh]
    simp only [y,map_mul,← IsScalarTower.algebraMap_apply k R E,mul_assoc]
  obtain ⟨b,hb⟩ := (hx.map (θ g)).ratio hy hs
  obtain ⟨a,ha⟩ := hr b
  exact ⟨a,by rw [hb,IsScalarTower.algebraMap_apply k R E,ha]⟩

end Septic.CurveIndex
