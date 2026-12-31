import Septic.CurveIndexMultiplierUnits

/-! Записка 04. §2, лемма 3. Снятие множителя над полем дробей факториальной модели с постоянными единицами. -/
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

theorem factorial_kills [Finite G] [UniqueFactorizationMonoid R]
    (hθ : ∀ g a, σ g (algebraMap R E a) = algebraMap R E (θ g a))
    (hr : ∀ b : Rˣ, ∃ t : kˣ, algebraMap k R (t : k) = (b : R))
    (hu : ∀ g h, u g * σ g (u h) = algebraMap k E (c g h) * u (g*h)) (hn : ∀ g, u g ≠ 0) :
    MultiplierKilled c 1 := by
  letI := Fintype.ofFinite G
  letI := Classical.choice (inferInstance : Nonempty (NormalizedGCDMonoid R))
  obtain ⟨d,x,hd,hx,he⟩ := primitive_clear (R:=R) u hn
  choose a ha using primitive_compare hθ hr hu hd hx he
  let r (g : G) := d / σ g d
  have hr' (g h : G) : r g * σ g (r h) = r (g*h) := by
    have hg : σ g d ≠ 0 := (map_ne_zero _).mpr hd
    unfold r
    rw [map_div₀,map_mul,div_mul_div_cancel₀ hg]
    rfl
  have hne (g : G) : r g ≠ 0 := div_ne_zero hd ((map_ne_zero _).mpr hd)
  apply compare_multipliers (a:=a) hu hr' hne
  intro g
  rw [pow_one,← ha]
  unfold r
  rw [div_mul_div_cancel₀ hd,mul_div_cancel_right₀ _ ((map_ne_zero (σ g)).mpr hd)]

theorem HasMultiplier.factorial_lift [Finite G] [UniqueFactorizationMonoid R]
    (ha : HasMultiplier A c)
    (hθ : ∀ g a, σ g (algebraMap R E a) = algebraMap R E (θ g a))
    (hr : ∀ b : Rˣ, ∃ t : kˣ, algebraMap k R (t : k) = (b : R))
    (hz : z ≠ 0) (hu : ∀ g, tensorAction σ A g z = u g • z)
    (hn : ∀ g, u g ≠ 0) : Linearizes A :=
  ha.lift (factorial_kills hθ hr (ha.on_line hz hu) hn)

end Septic.CurveIndex
