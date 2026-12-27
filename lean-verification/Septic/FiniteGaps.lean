import Septic.ParameterSpace

/-! Записка 45. Конечность множества лакун без применения
теоремы Римана–Роха. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {n g : ℕ}

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M)
include h

theorem CurveField.finite_gaps (hv : CurvePlace F v) : {j | IsGap F v j}.Finite := by
  classical
  obtain ⟨π,hπ,ho⟩ := uniformizer_order hv.1
  let z := π^(-1:ℤ)
  have hz : placeOrder v z = -1 := by unfold z; rw [order_zpow,ho,mul_one]
  have hx := hv.transcendental (x := z) (by omega)
  letI := finite_parameter h.fg h.trdeg hx
  let d := Module.finrank F⟮z⟯ M
  let b := Module.finBasis F⟮z⟯ M
  let A (w) := ∑ i : Fin d, poleOrder w (b i)
  obtain ⟨B,hB,hb⟩ := h.support (insert z (univ.image b))
  have hs : Supported F B z := hb _ (mem_insert_self _ _)
  have he : ∑ w ∈ B, poleOrder w z = d := h.degree hB hs hx
  have hh : v ∈ B := hs _ hv (by omega)
  by_contra hn
  obtain ⟨T,ht,hT⟩ := Set.Infinite.exists_subset_card_eq hn ((∑ w ∈ B, A w) + 2)
  let m := T.sup id
  let D (w) := m * poleOrder w z + A w
  have hd (w) (hw : CurvePlace F w) (hw' : w ∉ B) : D w = 0 := by
    have hh' (y) (hy : y ∈ insert z (univ.image b)) : poleOrder w y = 0 := by
      have hh := not_not.mp (mt (hb _ hy w hw) hw')
      simp [poleOrder,hh]
    unfold D A
    rw [hh' z (mem_insert_self _ _),mul_zero,zero_add]
    exact sum_eq_zero fun i _ => hh' (b i) (mem_insert_of_mem (mem_image_of_mem b (mem_univ i)))
  have ht' (j) (hj : j ∈ T) : IsGap F v j ∧ j ≤ D v := by
    have hj' : j ≤ m := le_sup (f := id) hj
    exact ⟨ht hj,by simpa [D,poleOrder,hz] using (hj'.trans (Nat.le_add_right m (A v)))⟩
  have hu := h.gap_dimension hv hh ht' hd (parameter_monomials hv hz b.linearIndependent m)
    (fun w _ a => parameter_poles z b m w a)
  have hl : ∑ w ∈ B, D w = m * d + ∑ w ∈ B, A w := by
    simp only [D,sum_add_distrib,← mul_sum,he]
  rw [hl,hT,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hu
  change d * (m + 1) + _ ≤ _ at hu
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm d m] at hu
  omega

end Septic
