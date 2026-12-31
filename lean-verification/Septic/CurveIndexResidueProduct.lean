import Septic.CurveIndexMultiplierMap

/-! Записка 04. §2, лемма 3. Циклическое произведение скаляров на движущейся прямой. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G E F : Type} [Field k] [Group G] [Field E] [Field F] [Algebra k E] [Algebra k F]
    {σ : G →* (E ≃ₐ[k] E)} {u : G → E} {c : G → G → kˣ}
    {x y : G} {r : E} {a : F} {β : F ≃ₐ[k] F} {n : ℕ}

theorem scalar_product
    (hu : ∀ g h, u g * σ g (u h) = algebraMap k E (c g h) * u (g*h)) (hn : ∀ g, u g ≠ 0)
    (hx : x^n = 1) : ∃ t : kˣ,
    ∏ i ∈ range n, σ (x^i) (u x) = algebraMap k E (t : k) := by
  have he : u 1 = algebraMap k E (c 1 1) := by
    have hh := hu 1 1
    rw [map_one,one_mul] at hh
    exact mul_right_cancel₀ (hn _) hh
  have hh (m : ℕ) : ∃ t : kˣ,
      ∏ i ∈ range m, σ (x^i) (u x) = algebraMap k E (t : k) * u (x^m) := by
    induction m with
    | zero =>
      refine ⟨(c 1 1)⁻¹,?_⟩
      rw [range_zero,prod_empty,pow_zero,he,← map_mul,← Units.val_mul,inv_mul_cancel,
        Units.val_one,map_one]
    | succ m ih =>
      obtain ⟨t,ht⟩ := ih
      refine ⟨t * c (x^m) x,?_⟩
      rw [prod_range_succ,ht,mul_assoc,hu,pow_succ,Units.val_mul,map_mul,mul_assoc]
  obtain ⟨t,ht⟩ := hh n
  exact ⟨t * c 1 1,by rw [ht,hx,he,Units.val_mul,map_mul]⟩

end Septic.CurveIndex
