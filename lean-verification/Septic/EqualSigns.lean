import Septic.ResidueConstants

/-! Записка 46. Если меньшая группа пуста, нормирующая карта
редуцируется во всю исходную семёрку меток. Это верно также
при наличии одной особой метки. -/
namespace Septic
open Finset IntermediateField
open scoped WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {S : Finset (Valuation M ℤᵐ⁰)}
    {y t : Label → M} {p q s : M} {g : ℕ} {v : Valuation M ℤᵐ⁰}
    {d : Valuation M ℤᵐ⁰ → SignProfile}

variable {D : IntermediateField k M} {u : Label → Resid v.valuationSubring}
    {U r : Resid v.valuationSubring} {b : SignProfile} [CharZero M]

theorem SignLimit.equal_chart [CharZero (Resid v.valuationSubring)]
    (H : SignLimit v t (fiberVector y t q) p q s u U r b) (h : BranchFiber y t p q s)
    (ha : b.A = ∅) (hh : HasHamilton y) : Hamiltonian u := by
  obtain ⟨x,hx,hx',he⟩ := hh
  have hn : ∃ j, u j ≠ U := by
    by_contra! hz
    exact H.inj.ne (by decide : (0 : Label) ≠ 1) ((hz 0).trans (hz 1).symm)
  obtain ⟨j,hj⟩ := hn
  let c := chartScale p q (t j) (fiberVector y t q j)
  let β := chartError p q (t j)
  let z (i : Label) := c*y i
  have hw (i) : Reduces v.valuationSubring (fiberVector y t q i) ((-r)*(u i-U)) := by
    rw [neg_mul]
    exact H.neg (by simp [ha])
  have hr := neg_ne_zero.mpr H.scale
  have hc : Reduces v.valuationSubring c (-r)⁻¹ :=
    reduces_scale H.left H.right (H.labels j) (hw j) hj hr
  have hg : ProjectivePair y z :=
    ⟨c,0,0,1,by simpa using hc.ne_zero (inv_ne_zero hr),fun i => by simp [z]⟩
  have hz (i) : Reduces v.valuationSubring (z i*(t i-q)) (signedValue univ u U i) := by
    have hu := hc.mul (hw i)
    simp only [fiberVector,inv_mul_cancel_left₀ hr,← mul_assoc] at hu
    simpa only [signedValue,mem_univ,if_true] using hu
  have hb := reduces_chart_error H.left H.right (H.labels j) hj
  have he' (i) := (reduces_factor H.left H.right hb H.labels i).ne_zero one_ne_zero
  have ht (i) : z i ^ 2 * (t i-q) = (1+(p-q)^2*β)*(t i-p) := by
    apply chart_adjusted (h.seven_squares j) h.scale (h.left j) (h.right j)
    rw [h.square,moving,mul_assoc,div_mul_cancel₀ _ (h.right i)]
  have hp := corrected_graph (sub_ne_zero.mpr h.distinct) he' ht
  apply reduce_injective hx hx' (he.trans (hg.trans hp)).symm _ H.inj
  intro i
  simpa only [repeated,mem_univ,if_true] using
    corrected_limit univ H.left H.right hb H.labels hz i

theorem FiniteFiber.equal_signs [IsAlgClosed D] [CharZero D]
    (h : FiniteFiber v y t p q s) (hv : CurvePlace D v) (hc : CurveField D M)
    (ht : ∀ i, t i ∈ D) (ho : 0 < diagonalOrder v p q) (hh : HasHamilton y)
    (he : IntrinsicProfile v y t p b) (ha : b.A = ∅) : HamiltonOver D t := by
  obtain ⟨u,U,r,b',H⟩ := h.on_diag ho
  obtain ⟨j,_⟩ := hc.residue_equiv hv
  letI := residue_charZero j.toRingHom
  have hi := H.intrinsic h.toBranchFiber
  have he' : b'.A.card = b.A.card := by
    apply (profile_parts (e := b') b.small (fun i _ => by simp [ha]) ?_).1
    intro i l hi' hl
    have hm (i) : b.mark = some i ↔ b'.mark = some i := (he.1 i).trans (hi.1 i).symm
    rw [he.2 i l (mt (hm i).mp hi') (mt (hm l).mp hl),hi.2 i l hi' hl]
  rw [ha,card_empty] at he'
  exact hc.hamilton_over hv ht H.labels (H.equal_chart h.toBranchFiber (card_eq_zero.mp he') hh)

end Septic
