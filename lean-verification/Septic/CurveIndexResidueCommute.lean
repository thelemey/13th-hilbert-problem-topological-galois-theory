import Septic.CurveIndexResidueFixed

/-! Записка 04. §2, лемма 3. Инерция и стабилизатор места обнаруживают косую часть множителя. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G E F : Type} [Field k] [Group G] [Field E] [Field F] [Algebra k E] [Algebra k F]
    {σ : G →* (E ≃ₐ[k] E)} {u : G → E} {c : G → G → kˣ}
    {x y : G} {r : E} {a : F} {β : F ≃ₐ[k] F} {n : ℕ}
variable {p : ScalarPlace k E F}

theorem ScalarPlace.skew [Finite G] [IsAlgClosed k]
    (hu : ∀ g h, u g * σ g (u h) = algebraMap k E (c g h) * u (g*h)) (hn : ∀ g, u g ≠ 0)
    (hx : p.over (σ x) 1) (hy : p.over (σ y) β) (h : Commute x y) : c x y = c y x := by
  obtain ⟨_,he⟩ := scalar_product hu hn (pow_orderOf_eq_one x)
  obtain ⟨_,hf⟩ := scalar_product hu hn (pow_orderOf_eq_one y)
  obtain ⟨a,ha,ha'⟩ := p.regular hx (orderOf_pos x) he
  obtain ⟨b,hb,hb'⟩ := p.regular hy (orderOf_pos y) hf
  obtain ⟨t,ht⟩ := p.inertia hx ha (orderOf_pos x) he
  have ht' : β a = a := by rw [← ht,β.commutes]
  have hl := p.mul (p.const (c y x : k)) (p.mul ha (hx hb))
  have hr := p.mul (p.const (c x y : k)) (p.mul hb (hy ha))
  rw [hu,h.eq,mul_left_comm] at hl
  rw [hu,ht',mul_comm b] at hr
  have hh := p.uniq hr hl
  apply Units.ext
  apply (algebraMap k F).injective
  exact mul_right_cancel₀ (mul_ne_zero ha' hb') hh

end Septic.CurveIndex
