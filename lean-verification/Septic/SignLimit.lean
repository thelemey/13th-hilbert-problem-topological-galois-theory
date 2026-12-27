import Septic.SignProfile
import Septic.MarkedTriple
import Septic.CorrectedLimit

/-! Записка 45. Данные в конечной карте над точкой диагонали.
Опорный корень можно выбрать с любым из двух знаков. -/
namespace Septic
open Finset
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {t w : Label → M} {p q s : M} {u : Label → Resid v.valuationSubring}
    {U r : Resid v.valuationSubring} {d : SignProfile} {i j k : Label}

structure SignLimit (v : Valuation M ℤᵐ⁰) (t w : Label → M) (p q s : M)
    (u : Label → Resid v.valuationSubring) (U r : Resid v.valuationSubring)
    (d : SignProfile) : Prop where
  ne : p ≠ q
  scale : r ≠ 0
  inj : Function.Injective u
  left : Reduces v.valuationSubring p U
  right : Reduces v.valuationSubring q U
  unit : Reduces v.valuationSubring s (r^2)
  labels : ∀ i, Reduces v.valuationSubring (t i) (u i)
  values : ∀ i, Reduces v.valuationSubring (w i) (r*signedValue d.A u U i)
  sq : ∀ i, w i ^ 2 = s*((t i-p)*(t i-q))
  marked : ∀ i, d.mark = some i ↔ u i = U

namespace SignLimit
variable (h : SignLimit v t w p q s u U r d)
include h

theorem pos (hi : i ∈ d.A) : Reduces v.valuationSubring (w i) (r*(u i-U)) := by
  simpa only [signedValue,if_pos hi] using h.values i

theorem neg (hi : i ∉ d.A) : Reduces v.valuationSubring (w i) (-(r*(u i-U))) := by
  simpa only [signedValue,if_neg hi,mul_neg] using h.values i

theorem mult_pos : 0 < placeOrder v (p-q) :=
  (show Reduces v.valuationSubring (p-q) 0 by simpa using h.left.sub h.right).order_positive
    (sub_ne_zero.mpr h.ne)

theorem anchor (hm : d.mark = some i) :
    ∃ b z B, MarkedAt v p q s b z (t i) (w i) U r B := by
  obtain ⟨l,hl⟩ := exists_ne i
  have he := (h.marked i).mp hm
  have hj : u l ≠ U := he ▸ h.inj.ne hl
  have hz : Reduces v.valuationSubring (w i) 0 := by
    simpa [he] using h.neg (d.outside i hm)
  have ht : Reduces v.valuationSubring (t i) U := he ▸ h.labels i
  by_cases ha : l ∈ d.A
  · exact ⟨t l,w l,u l,h.ne,h.scale,hj,h.left,h.right,h.unit,h.labels l,h.pos ha,ht,hz,
      h.sq l,h.sq i⟩
  · exact ⟨t l,-w l,u l,h.ne,h.scale,hj,h.left,h.right,h.unit,h.labels l,
      by simpa using (h.neg ha).negative,ht,hz,by rw [neg_sq,h.sq],h.sq i⟩

end SignLimit
end Septic
