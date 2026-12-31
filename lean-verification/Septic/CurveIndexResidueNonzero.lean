import Septic.CurveIndexResiduePlace

/-! Записка 04. §2, лемма 3. Стабильность специализации исключает нули и полюса коцепи. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G E F : Type} [Field k] [Group G] [Field E] [Field F] [Algebra k E] [Algebra k F]
    {σ : G →* (E ≃ₐ[k] E)} {u : G → E} {c : G → G → kˣ}
    {x y : G} {r : E} {a : F} {β : F ≃ₐ[k] F} {n : ℕ}
variable {p : ScalarPlace k E F}

theorem ScalarPlace.cycle_ne (h : p.over (σ x) β) (hr : p.atValue r a) (hn : 0 < n)
    {t : kˣ} (he : ∏ i ∈ range n, σ (x^i) r = algebraMap k E (t : k)) : a ≠ 0 := by
  have hh := p.cycle h hr n
  rw [he] at hh
  have hu := p.uniq hh (p.const (t : k))
  intro hz
  have h₀ : ∏ i ∈ range n, (β^i) a = 0 :=
    prod_eq_zero (mem_range.mpr hn) (by rw [hz,map_zero])
  exact (map_ne_zero_iff (algebraMap k F) (algebraMap k F).injective).mpr t.ne_zero
    (hu.symm.trans h₀)

theorem ScalarPlace.regular (h : p.over (σ x) β) (hn : 0 < n)
    {t : kˣ} (he : ∏ i ∈ range n, σ (x^i) r = algebraMap k E (t : k)) :
    ∃ a : F, p.atValue r a ∧ a ≠ 0 := by
  rcases p.total r with ⟨a,ha⟩|⟨a,ha⟩
  · exact ⟨a,ha,p.cycle_ne h ha hn he⟩
  have hu : ∏ i ∈ range n, σ (x^i) r⁻¹ = algebraMap k E ((t⁻¹ : kˣ) : k) := by
    simp only [map_inv₀,prod_inv_distrib,he,Units.val_inv_eq_inv_val]
  have hh := p.cycle_ne h ha hn hu
  exact ⟨a⁻¹,by simpa only [inv_inv] using p.inv ha hh,inv_ne_zero hh⟩

end Septic.CurveIndex
