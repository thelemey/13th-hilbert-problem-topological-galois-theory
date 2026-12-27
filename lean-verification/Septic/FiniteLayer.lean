import Septic.FiberDiscriminant
import Septic.PoleDiscriminant
import Septic.RamificationDegree

/-! Записка 45. Множество мест над одним конечным значением,
его степень и суммарный вклад в ветвление. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {n g : ℕ}
    {u : Fin n → M} {K : IntermediateField F M}
    {a : F} {b : Fin n → ℕ} {d : Derivation F M M}

def FiniteLayer (x : M) (a : F) (S : Finset (Valuation M ℤᵐ⁰)) : Prop :=
  ∀ w, w ∈ S ↔ CurvePlace F w ∧ w (algebraMap F M a - x) < 1

theorem shift_parameter (x : M) (a : F) : F⟮algebraMap F M a - x⟯ = F⟮x⟯ := by
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr (F⟮x⟯.sub_mem (F⟮x⟯.algebraMap_mem a)
      (mem_adjoin_simple_self _ _))
  · apply adjoin_simple_le_iff.mpr
    let K := F⟮algebraMap F M a - x⟯
    have hh := K.sub_mem (K.algebraMap_mem a) (mem_adjoin_simple_self F (algebraMap F M a - x))
    rwa [sub_sub_cancel] at hh

theorem shift_transcendental (hx : Transcendental F x) (a : F) :
    Transcendental F (algebraMap F M a - x) := by
  intro ha
  have hh := (isAlgebraic_algebraMap a).sub ha
  rw [sub_sub_cancel] at hh
  exact hx hh

theorem FiniteLayer.integral (hs : FiniteLayer x a S) (hv : v ∈ S) : v x ≤ 1 := by
  obtain ⟨h,h'⟩ := (hs v).mp hv
  have he := v.map_sub_le (h.2 a) h'.le
  rwa [sub_sub_cancel] at he

theorem FiniteLayer.same {c : F} {T : Finset (Valuation M ℤᵐ⁰)}
    (hs : FiniteLayer x a S) (ht : FiniteLayer x c T) (hv : v ∈ S) (hv' : v ∈ T) : a = c := by
  obtain ⟨h,h₁⟩ := (hs v).mp hv
  have h₂ := ((ht v).mp hv').2
  have he := (v.map_sub _ _).trans_lt (max_lt h₁ h₂)
  rw [sub_sub_sub_cancel_right,← map_sub] at he
  by_contra hn
  have hh := (order_pos v ((map_ne_zero_iff _ (algebraMap F M).injective).mpr
    (sub_ne_zero.mpr hn))).mpr he
  rw [h.constant_order] at hh
  exact lt_irrefl _ hh

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M) (hx : Transcendental F x)
include h hx

theorem CurveField.layer (a : F) : ∃ S, FiniteLayer x a S ∧
    ∑ w ∈ S, placeOrder w (algebraMap F M a - x) = (Module.finrank F⟮x⟯ M : ℤ) := by
  have ht := shift_transcendental hx a
  obtain ⟨T,hT,he⟩ := zero_divisor ht (finite_parameter h.fg h.trdeg ht)
  exact ⟨T,hT,he.trans (congrArg (fun K : IntermediateField F M => (Module.finrank K M : ℤ))
    (shift_parameter x a))⟩

theorem CurveField.layer_total (hd : d ≠ 0) (hs : FiniteLayer x a S)
    (he : ∑ w ∈ S, placeOrder w (algebraMap F M a - x) = (n:ℤ)) :
    ∑ w ∈ S, ramificationTerm d x w = (n:ℤ)-S.card := by
  have hh (w) (hw : w ∈ S) : ramificationTerm d x w =
      placeOrder w (algebraMap F M a - x) - 1 := by
    obtain ⟨hv,hl⟩ := (hs w).mp hw
    have hn : algebraMap F M a - x ≠ 0 := fun h₀ =>
      shift_transcendental hx a (h₀.symm ▸ isAlgebraic_zero)
    have ho := (order_pos w hn).mpr hl
    have ha := h.finite_term hv hd (a := a) (x := x) (by unfold fiberMult; omega)
    rw [ha,fiberMult,Int.toNat_of_nonneg ho.le]
  rw [sum_congr rfl hh,sum_sub_distrib,he,sum_const,nsmul_eq_mul,mul_one]

end Septic
