import Septic.PoleFunctional

/-! Записка 45. Для дивизора полюсов D достаточно проверять
старшие коэффициенты вне выбранных лакун и одно постоянное слагаемое. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {n g : ℕ}

variable {T : Finset ℕ} {D : Valuation M ℤᵐ⁰ → ℕ}
    [CharZero M] [IsAlgClosed F] (h : CurveField F M)
include h

theorem CurveField.no_small (hv : CurvePlace F v) (hx : x ≠ 0)
    (hi : ∀ w, CurvePlace F w → w x ≤ 1) : v x = 1 := by
  refine (hi v hv).eq_or_lt.resolve_right fun he => ?_
  obtain ⟨B,hB,hs⟩ := curve_product h.fg h.trdeg x
  have hp := (order_pos v hx).mpr he
  have hh := sum_pos' (s := B) (f := fun w => placeOrder w x)
    (fun w hw => order_nonneg _ (hi w ((hB w).mp hw).1))
    ⟨v,(hB v).mpr ⟨hv,hp.ne'⟩,hp⟩
  exact hh.ne' hs

theorem CurveField.separate_poles (hv : CurvePlace F v) (hs : v ∈ S)
    (ht : ∀ j ∈ T, IsGap F v j ∧ j ≤ D v)
    (hd : ∀ w, CurvePlace F w → w ∉ S → D w = 0) :
    ∃ B : Finset (Σ _ : Valuation M ℤᵐ⁰, ℕ), B.card + T.card = ∑ w ∈ S, D w ∧
      ∃ L : M →ₗ[F] (Option ↥B → F), ∀ y : M,
        (∀ w, CurvePlace F w → poleOrder w y ≤ D w) → L y = 0 → y = 0 := by
  classical
  choose! ℓ hℓ using fun w (hw : CurvePlace F w) => h.pole_functionals hw
  let U := S.sigma (fun w => Icc 1 (D w))
  let Z := T.image (fun j => Sigma.mk (β := fun _ => ℕ) v j)
  have he : Z ⊆ U := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_sigma.mpr ⟨hs,mem_Icc.mpr ⟨(ht j hj).1.1,(ht j hj).2⟩⟩
  let B := U \ Z
  have hc : B.card + T.card = ∑ w ∈ S, D w := by
    have hh : Z.card = T.card := card_image_of_injective _ (fun _ _ h' => by simpa using h')
    rw [← hh,show B = U \ Z from rfl,card_sdiff_of_subset he,
      Nat.sub_add_cancel (card_le_card he)]
    simp [U,card_sigma,Nat.card_Icc]
  let f : Option ↥B → M →ₗ[F] F := fun i =>
    i.elim (ℓ v 0) (fun j => ℓ j.val.1 j.val.2)
  refine ⟨B,hc,LinearMap.pi f,fun y hy hy' => ?_⟩
  by_contra hn
  have hp (w : Valuation M ℤᵐ⁰) (hw : CurvePlace F w) (ha : 1 < w y) :
      w = v ∧ poleOrder w y ∈ T := by
    have hb := hy w hw
    have hj : 0 < poleOrder w y := by
      have hh := order_of_pole w ha
      unfold poleOrder
      omega
    have hw' : w ∈ S := by
      by_contra hh
      rw [hd w hw hh] at hb
      omega
    have hi : ⟨w,poleOrder w y⟩ ∈ U := mem_sigma.mpr ⟨hw',mem_Icc.mpr ⟨hj,hb⟩⟩
    by_cases hz : ⟨w,poleOrder w y⟩ ∈ Z
    · obtain ⟨j,hj',heq⟩ := mem_image.mp hz
      have eq := congrArg Sigma.fst heq
      change v = w at eq
      subst w
      exact ⟨rfl,(show j = poleOrder v y by simpa using heq) ▸ hj'⟩
    have hz' : ⟨w,poleOrder w y⟩ ∈ B := mem_sdiff.mpr ⟨hi,hz⟩
    have hf := congrFun hy' (some ⟨_,hz'⟩)
    exact (hℓ w hw (poleOrder w y) y hn (by unfold poleOrder at hj ⊢; omega) hf).elim
  have hu (w) (hw : CurvePlace F w) (hne : w ≠ v) : w y ≤ 1 :=
    le_of_not_gt fun ha => hne (hp w hw ha).1
  have hi (w) (hw : CurvePlace F w) : w y ≤ 1 := by
    by_contra! ha
    obtain ⟨rfl,hj⟩ := hp w hw ha
    have hh := order_of_pole w ha
    exact (ht _ hj).1.2 ⟨y,hn,by unfold poleOrder; omega,hu⟩
  exact hℓ v hv 0 y hn (by simp [order_of_unit _ (h.no_small hv hn hi)]) (congrFun hy' none)

end Septic
