import Septic.CurveIndexResidueCommute

/-! Записка 04. §2, лемма 3. Коммутирование на всём представлении из эквивариантной рациональной карты и места. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G E F : Type} [Field k] [Group G] [Field E] [Field F] [Algebra k E] [Algebra k F]
    {σ : G →* (E ≃ₐ[k] E)} {u : G → E} {c : G → G → kˣ}
    {x y : G} {r : E} {a : F} {β : F ≃ₐ[k] F} {n : ℕ}
variable {p : ScalarPlace k E F}
open scoped TensorProduct
variable {V : Type} [AddCommGroup V] [Module k V] {A : G → V ≃ₗ[k] V} {z : E ⊗[k] V}

theorem HasMultiplier.commutes_over [Finite G] [IsAlgClosed k]
    (ha : HasMultiplier A c) (hz : z ≠ 0) (hu : ∀ g, tensorAction σ A g z = u g • z)
    (hx : p.over (σ x) 1) (hy : p.over (σ y) β) (h : Commute x y) :
    Commute (A x) (A y) := by
  have hn (g) : u g ≠ 0 := by
    intro he
    have hh := hu g
    rw [he,zero_smul] at hh
    let T := TensorProduct.congr (σ g).toLinearEquiv (A g)
    exact hz (T.map_eq_zero_iff.mp hh)
  have he := p.skew (ha.on_line hz hu) hn hx hy h
  apply LinearEquiv.ext
  intro v
  rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,ha,ha,h.eq,he]

end Septic.CurveIndex
