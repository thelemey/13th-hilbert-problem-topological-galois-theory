import Septic.NinetyProfile

/-! Записка 52. Вклады трёх разветвлённых слоёв в дивизор определителя. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {m n e : ℤ} {π : M} {ι : Type} [Fintype ι]
open Matrix
variable [DecidableEq ι] {A : Matrix ι ι M} {C : Matrix ι ι k} {r : ι → ℤ}
variable {V : Submodule k⟮s⟯ (ι → M)} {u : ι → M}
variable {B : Layers l s} {d : ι → ℤ} {j : ι}
variable [IsAlgClosed k] [CharZero k] [CharZero M] (m₀ : Model l s z)
variable {a₂ a₄ a₇ : ℤ} (F : Minimal B V d A) (hu : Uniform V) (hp : Profile B V a₂ a₄ a₇)

include F m₀ hu hp

theorem Minimal.two_det (hv : v ∈ B.two) :
    placeOrder v A.det = a₂ - (Fintype.card ι : ℤ) := by
  let w : Place k M := ⟨v,((B.two_mem v).mp hv).1⟩
  have hw : Value w s (branch l) := finite_value B.two_mem hv
  obtain ⟨P,hP⟩ := hp.two w hv
  have hh := F.finite_det m₀ hu hw P (by rw [m₀.index_two hw]; rfl)
  have hc : B.coeff w.val = 1 := by
    have ha : v ∉ B.four := fun h => m₀.parameter.branch_ne (B.two_mem.same B.four_mem hv h)
    have hb : v ∉ B.seven := fun h =>
      ((B.seven_mem v).mp h).2.not_ge (order_nonneg _ (B.two_mem.integral hv))
    simp [w,Layers.coeff,hv,ha,hb]
  rw [hc,hP,mul_one] at hh
  exact hh

theorem Minimal.four_det (hv : v ∈ B.four) :
    placeOrder v A.det = a₄ - (Fintype.card ι : ℤ) := by
  let w : Place k M := ⟨v,((B.four_mem v).mp hv).1⟩
  have hw : Value w s 0 := finite_value B.four_mem hv
  obtain ⟨P,hP⟩ := hp.four w hv
  have hh := F.finite_det m₀ hu hw P (by rw [m₀.index_four hw]; rfl)
  have hc : B.coeff w.val = 1 := by
    have ha : v ∉ B.two := fun h => m₀.parameter.branch_ne (B.two_mem.same B.four_mem h hv)
    have hb : v ∉ B.seven := fun h =>
      ((B.seven_mem v).mp h).2.not_ge (order_nonneg _ (B.four_mem.integral hv))
    simp [w,Layers.coeff,hv,ha,hb]
  rw [hc,hP,mul_one] at hh
  exact hh

theorem Minimal.seven_det (hv : v ∈ B.seven) :
    placeOrder v A.det = a₇ + 5*(Fintype.card ι : ℤ) - 7*(∑ i, d i) := by
  obtain ⟨ht,hn⟩ := (B.seven_mem v).mp hv
  let w : Place k M := ⟨v,ht⟩
  have hw : 1 < w.val s := lt_of_not_ge fun h => hn.not_ge (order_nonneg _ h)
  obtain ⟨P,hP⟩ := hp.seven w hv
  have hh := F.infinite_det m₀ hu hw P
  rw [hP] at hh
  exact hh

end Septic.Ninety
