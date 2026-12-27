import Septic.WeierstrassGaps
import Septic.CurveResidue

/-! Записка 45. Подсчёт лакун по классам вычетов
и степень отображения с единственным полюсом. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {n g : ℕ}

theorem GapBound.table (h : GapBound F v g) (n : ℕ) :
    ∃ (b : Fin n → ℕ) (u : Fin n → M),
      (∀ i, SinglePole F v (i.val+n*b i) (u i)) ∧ ∑ i, b i ≤ g := by
  choose b u hu hg using fun i : Fin n => h.least i
  obtain ⟨T,ht,hT⟩ := h
  let B := univ.sigma (fun i : Fin n => range (b i))
  have he : B.card = ∑ i, b i := by simp [B,card_sigma]
  refine ⟨b,u,hu,he ▸ le_trans ?_ ht⟩
  apply card_le_card_of_injOn (fun a : Σ _ : Fin n, ℕ => a.1.val + n*a.2)
  · rintro ⟨i,a⟩ ha
    exact hT _ (hg i a (mem_range.mp (mem_sigma.mp ha).2))
  · rintro ⟨i,a⟩ _ ⟨j,c⟩ _ he'
    obtain ⟨rfl,rfl⟩ := residue_inj i j a c he'
    rfl

theorem SinglePole.transcendental [IsAlgClosed F] (hp : SinglePole F v n x)
    (hv : CurvePlace F v) (hn : 0 < n) : Transcendental F x :=
  hv.transcendental (by rw [hp.2.1];omega)

theorem SinglePole.degree [IsAlgClosed F] [CharZero M] (hp : SinglePole F v n x)
    (hv : CurvePlace F v) (hn : 0 < n) (h : CurveField F M) :
    Module.finrank F⟮x⟯ M = n := by
  have hx := hp.transcendental hv hn
  obtain ⟨T,hT,ht⟩ := pole_divisor hx (finite_parameter h.fg h.trdeg hx)
  rw [sum_eq_single v] at ht
  · rw [hp.2.1] at ht
    omega
  · intro w hw he
    have hh := (hT w).mp hw
    exact (hh.2.not_ge (order_nonneg w (hp.2.2 w hh.1 he))).elim
  · intro hv'
    exact (hv' ((hT v).mpr ⟨hv,by rw [hp.2.1];omega⟩)).elim

theorem sum_pole_orders (b : Fin n → ℕ) (hb : ∑ i, b i ≤ g) :
    2 * (∑ i : Fin n, (i.val+n*b i : ℕ)) ≤ n*(n-1)+2*n*g := by
  have he : 2 * ∑ i : Fin n, i.val = n*(n-1) := by
    rw [← sum_range fun i => i,Nat.mul_comm]
    exact sum_range_id_mul_two n
  rw [sum_add_distrib,← mul_sum,mul_add,he,← mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _

end Septic
