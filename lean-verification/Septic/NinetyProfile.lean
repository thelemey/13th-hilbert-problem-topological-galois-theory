import Septic.NinetyInfiniteStep
import Septic.NinetyEigen

/-! Записка 52. Суммарные длины по трём типам инерции и вычисление на минимальной системе. -/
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

structure Profile (B : Layers l s) (V : Submodule k⟮s⟯ (ι → M)) (a₂ a₄ a₇ : ℤ) : Prop where
  two : ∀ w : Place k M, w.val ∈ B.two → ∃ P : WeightChart w V 2, P.length 1 = a₂
  four : ∀ w : Place k M, w.val ∈ B.four → ∃ P : WeightChart w V 4, P.length 1 = a₄
  seven : ∀ w : Place k M, w.val ∈ B.seven → ∃ P : WeightChart w V 7, P.length 2 = a₇

variable (F : Minimal B V d A) (hu : Uniform V)
include F m₀ hu

theorem Minimal.finite_det (hw : Value w s a) (P : WeightChart w V e)
    (he : (Nat.card (inertia k⟮s⟯ w) : ℤ) = e) :
    placeOrder w.val A.det =
      P.length (B.coeff w.val) - (Fintype.card ι : ℤ)*B.coeff w.val := by
  have hh := F.at_finite m₀ hu hw
  rw [he] at hh
  have hv := Reduces.val_le (show Reduces _ _ _ from hw)
  have ht := P.determinant m₀.properties.1 F.1.independent F.1.member
    (fun j => (F.1.bounds j).1 w hv) hh
  rw [ht,neg_neg,mul_neg]
  ring

theorem Minimal.infinite_det (hw : 1 < w.val s) (P : WeightChart w V 7) :
    placeOrder w.val A.det =
      P.length 2 + 5*(Fintype.card ι : ℤ) - 7*(∑ i, d i) := by
  have hn : s ≠ 0 := fun he => m₀.trans (he.symm ▸ isAlgebraic_zero)
  have hh := P.determinant m₀.properties.1 (F.1.rebased_det hn) F.1.rebased_member
    (F.1.rebased_bound m₀ hw) (F.at_infinity m₀ hu hw)
  have he : P.length (-5) = P.length 2 := by
    exact sum_congr rfl fun i _ => by omega
  rw [F.1.rebased_order m₀ hw,he] at hh
  omega

theorem Minimal.unramified (hv : CurvePlace k v) (hn : v ∉ B.support) :
    placeOrder v A.det = 0 := by
  have ht : v ∉ B.two ∪ B.four ∪ B.seven := hn
  simp only [mem_union,not_or] at ht
  have h₀ : v s ≤ 1 := le_of_not_gt fun h =>
    ht.2 ((B.seven_mem v).mpr ⟨hv,order_of_pole v h⟩)
  let p : Place k M := ⟨v,hv⟩
  obtain ⟨a,ha⟩ := value_exists (w:=p) m₀.properties.1 h₀
  have hh : v (algebraMap k M a - s) < 1 := small_iff.mpr ha
  have h₁ : a ≠ 0 := fun he => ht.1.2 ((B.four_mem v).mpr ⟨hv,he ▸ hh⟩)
  have h₂ : a ≠ branch l := fun he => ht.1.1 ((B.two_mem v).mpr ⟨hv,he ▸ hh⟩)
  have he := F.finite_det m₀ hu ha (ordinary_chart p V) (by rw [m₀.index_one ha h₁ h₂]; rfl)
  have hc : B.coeff p.val = 0 := not_ne_iff.mp (mt (B.supported.cover _) hn)
  rw [hc] at he
  simpa [WeightChart.length,ordinary_chart] using he

end Septic.Ninety
