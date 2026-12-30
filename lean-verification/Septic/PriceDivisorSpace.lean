import Septic.PriceBundle

/-! Записка 58. §3. Пространства сечений дивизоров обоих знаков и их произведения. -/
namespace Septic.Price
open Finset Module
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}

def Degree (k : Type) [Field k] [Algebra k D] (f : Valuation D ℤᵐ⁰ → ℤ) (m : ℕ) :=
  ∃ S, Pic.Support k f S ∧ ∑ w ∈ S, f w = (m:ℤ)

def timesDiv (n : ℕ) (f : Valuation D ℤᵐ⁰ → ℤ) (w : Valuation D ℤᵐ⁰) := (n:ℤ) * f w

theorem Degree.times (h : Degree k f m) (n : ℕ) : Degree k (timesDiv n f) (n*m) := by
  obtain ⟨S,hs,hh⟩ := h
  refine ⟨S,⟨hs.valid,fun w hw => hs.cover _ (right_ne_zero_of_mul hw)⟩,?_⟩
  rw [show (∑ w ∈ S, timesDiv n f w) = (n:ℤ)*∑ w ∈ S, f w from (mul_sum ..).symm,
    hh,Nat.cast_mul]

noncomputable def divisorSpace (k : Type) [Field k] [Algebra k D] (f : Valuation D ℤᵐ⁰ → ℤ) :=
  sections k (fun w : Point k D => w.val) point_bound (fun w => WithZero.exp (f w.val))

theorem mem_series (hz : z ≠ 0) : z ∈ divisorSpace k f ↔
    ∀ w : Point k D, 0 ≤ placeOrder w.val z + f w.val := by
  change (∀ w : Point k D, w.val z ≤ WithZero.exp (f w.val)) ↔ _
  apply forall_congr'
  intro w
  rw [← WithZero.log_le_log (val_ne_zero _ hz) (WithZero.exp_ne_zero _),
    WithZero.log_exp,placeOrder]
  omega

theorem series_pow (ha : a ∈ divisorSpace k f) (n : ℕ) : a^n ∈ divisorSpace k (timesDiv n f) := by
  intro w
  dsimp only [timesDiv]
  rw [map_pow,← nsmul_eq_mul,WithZero.exp_nsmul]
  exact pow_le_pow_left₀ zero_le' (ha w) n

theorem series_prod {ι : Type} [Fintype ι] {x : ι → D} (hx : ∀ i, x i ∈ divisorSpace k f) :
    (∏ i, x i) ∈ divisorSpace k (timesDiv (Fintype.card ι) f) := by
  intro w
  dsimp only [timesDiv]
  rw [map_prod,← nsmul_eq_mul,WithZero.exp_nsmul]
  calc
    _ ≤ ∏ _i : ι, WithZero.exp (f w.val) := prod_le_prod' fun i _ => hx i w
    _ = _ := by rw [prod_const,card_univ]

end Septic.Price
