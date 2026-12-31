import Septic.CurveIndexMultiplierMap

/-! Записка 04. §2, лемма 3. Сравнение двух действий на степени расслоения по общей прямой. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {A : G → V ≃ₗ[k] V} {c : G → G → kˣ} {h : G} {v : V} {t : kˣ} {m n : ℕ}
open scoped TensorProduct
variable {E : Type} [Field E] [Algebra k E] {σ : G →* (E ≃ₐ[k] E)}
    {z : E ⊗[k] V}

theorem compare_multipliers {u r : G → E} {a : G → kˣ}
    (hu : ∀ g h, u g * σ g (u h) = algebraMap k E (c g h) * u (g*h))
    (hr : ∀ g h, r g * σ g (r h) = r (g*h)) (hn : ∀ g, r g ≠ 0)
    (he : ∀ g, u g ^ m = algebraMap k E (a g) * r g) : MultiplierKilled c m := by
  refine ⟨a,fun g h => ?_⟩
  have hh := congrArg (fun x : E => x ^ m) (hu g h)
  dsimp only at hh
  rw [mul_pow,mul_pow,← map_pow (σ g),he,he,he,map_mul,(σ g).commutes,
    mul_mul_mul_comm,hr,← mul_assoc] at hh
  apply Units.ext
  apply (algebraMap k E).injective
  rw [Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_mul,map_pow]
  exact mul_right_cancel₀ (hn _) hh

theorem HasMultiplier.compare_line (ha : HasMultiplier A c) {u r : G → E} {a : G → kˣ}
    (hz : z ≠ 0) (hu : ∀ g, tensorAction σ A g z = u g • z)
    (hr : ∀ g h, r g * σ g (r h) = r (g*h)) (hn : ∀ g, r g ≠ 0)
    (he : ∀ g, u g ^ m = algebraMap k E (a g) * r g) : MultiplierKilled c m :=
  compare_multipliers (ha.on_line hz hu) hr hn he

end Septic.CurveIndex
