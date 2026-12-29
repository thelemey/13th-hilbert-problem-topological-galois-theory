import Septic.SecondKind
import Septic.GenusForms

/-! Записка 49, §7. Оценка снизу канонической степени подсчётом дифференциалов. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}

noncomputable def plusPole (d : Derivation F M M) (v : Valuation M ℤᵐ⁰) (r : ℕ)
    (w : Valuation M ℤᵐ⁰) : ℕ :=
  (canonicalCoeff d w + (if w = v then (r:ℤ)+1 else 0)).toNat

theorem order_ge_of_bound {w : Valuation M ℤᵐ⁰} {b : M}
    (ha : a ≠ 0) (hh : w a ≤ w b) : placeOrder w b ≤ placeOrder w a := by
  have hb : b ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hh
    exact val_ne_zero w ha (le_antisymm hh zero_le')
  have he := order_nonneg w (p := a/b) (by rw [w.map_div]; exact div_le_one_of_le₀ hh zero_le')
  rw [order_div w ha hb] at he
  omega

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M) (hd : d ≠ 0)
include h hd

theorem CurveField.many_forms (hv : CurvePlace F v) (r : ℕ) :
    ∃ b : ({i | IsGap F v i} ⊕ Fin r) → M,
      (∀ w, CurvePlace F w → ∀ i, poleOrder w (b i) ≤ plusPole d v r w) ∧
      (∀ i, b i ≠ 0) ∧ Function.Injective (fun i => placeOrder v (b i)) := by
  choose u hu hr ho using fun i : {i | IsGap F v i} => h.form_of_gap hd hv i.property
  choose t ht he hs using fun i : Fin r => h.pole_form hd hv i.val
  let b := Sum.elim u t
  refine ⟨b,?_,?_,?_⟩
  · intro w hw i
    unfold poleOrder plusPole canonicalCoeff
    rcases i with i|i
    · have hh := (hr i).order hw (hu i)
      change (-placeOrder w (u i)).toNat ≤ _
      split <;> omega
    change (-placeOrder w (t i)).toNat ≤ _
    split
    · subst w
      have := hs i
      omega
    · rename_i hn
      have := order_ge_of_bound (ht i) (he i w hw hn)
      omega
  · rintro (i|i)
    · exact hu i
    exact ht i
  rintro (i|i) (j|j) hij <;> simp only [b,Sum.elim_inl,Sum.elim_inr] at hij
  · have := ho i
    have := ho j
    exact congrArg Sum.inl (Subtype.ext (by omega))
  · have := ho i
    have := hs j
    omega
  · have := hs i
    have := ho j
    omega
  have := hs i
  have := hs j
  exact congrArg Sum.inr (Fin.ext (by omega))

theorem CurveField.count_forms (hv : CurvePlace F v)
    {r : ℕ} {S : Finset (Valuation M ℤᵐ⁰)} (hs : CanonicalSupport d S) (hv' : v ∈ S)
    (ht : ∀ i, IsGap F v i → i ≤ plusPole d v r v) :
    2 * gapGenus F M + r ≤ (∑ w ∈ S, plusPole d v r w) + 1 := by
  letI := (h.finite_gaps hv).fintype
  let T := (h.finite_gaps hv).toFinset
  have hh (i) (hi : i ∈ T) : IsGap F v i ∧ i ≤ plusPole d v r v := by
    have hi' : IsGap F v i := (h.finite_gaps hv).mem_toFinset.mp hi
    exact ⟨hi',ht _ hi'⟩
  have he (w) (hw : CurvePlace F w) (hn : w ∉ S) : plusPole d v r w = 0 := by
    have hw' : w ≠ v := by rintro rfl; contradiction
    rw [plusPole,if_neg hw',not_ne_iff.mp (mt (hs.cover w hw) hn)]
    rfl
  obtain ⟨b,hb,hn,hi⟩ := h.many_forms hd hv r
  have hl := h.gap_dimension hv hv' hh he (independent_orders hv hn hi) hb
  have ht' : T.card = gapGenus F M := by
    rw [h.genus_eq hv,Set.ncard_eq_toFinset_card _ (h.finite_gaps hv)]
  have he' : Fintype.card {i | IsGap F v i} = gapGenus F M := by
    rw [h.genus_eq hv,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  rw [Fintype.card_sum,he',Fintype.card_fin,ht'] at hl
  omega

end Septic
