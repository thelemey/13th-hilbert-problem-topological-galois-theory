import Septic.MarkedLimit

/-! Записка 46. Оставшиеся размеры группы при совпадении в метке.
Переносим предел из поля вычетов обратно в исходное поле. -/
namespace Septic
open Finset IntermediateField
open scoped WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {S : Finset (Valuation M ℤᵐ⁰)}
    {y t : Label → M} {p q s : M} {g : ℕ} {v : Valuation M ℤᵐ⁰}
    {d : Valuation M ℤᵐ⁰ → SignProfile}

variable {D : IntermediateField k M} {i : Label} [CharZero k] [CharZero M]

def RemainingGroup (t : Label → M) (i : Label) : Prop :=
  ∃ A : Finset Label, i ∉ A ∧ (A.card = 4 ∨ A.card = 5) ∧ Hamiltonian (repeated A t (t i))

omit [CharZero k] [CharZero M] in
theorem RemainingGroup.pullback {x : Label → M} (h : RemainingGroup x i)
    (he : ProjectivePair t x) : RemainingGroup t i := by
  obtain ⟨A,hi,ha,hA⟩ := h
  exact ⟨A,hi,ha,hA.pullback (he.repeated_at A i)⟩

theorem FiniteFiber.marked_groups [IsAlgClosed D] (h : FiniteFiber v y t p q s)
    (hv : CurvePlace D v) (hc : CurveField D M) (ht : ∀ l, t l ∈ D)
    (hf : FreeCross k t) (ho : 0 < diagonalOrder v p q) (hh : HasHamilton y)
    (hm : 0 < fiberMult v p (t i)) : HamiltonZero t i ∨ RemainingGroup t i := by
  obtain ⟨e,he⟩ := hc.residue_equiv hv
  letI := residue_charZero e.toRingHom
  let φ := D.val.toRingHom.comp e.symm.toRingHom
  obtain ⟨u,U,r,b,H⟩ := h.on_diag ho
  have hb := ((H.intrinsic h.toBranchFiber).1 i).mpr hm
  have hu := (H.marked i).mp hb
  have hφ (l) : φ (u l) = t l :=
    congrArg D.val (e.symm_apply_eq.mpr ((H.labels l).unique (he ⟨_,ht l⟩)))
  by_cases ha : b.A = ∅
  · exact .inl (H.six_signs h.toBranchFiber hv hc ht ha hb hh)
  right
  have hi := b.outside i hb
  have hn := nonempty_iff_ne_empty.mpr ha
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr ha
  have hj' : u j ≠ U := hu ▸ H.inj.ne (show j ≠ i by rintro rfl; exact hi hj)
  obtain ⟨x,hx,hx',hg⟩ := hh
  have hb' := balanced_chart hj hj' H.left H.right H.scale H.labels H.inj H.values
    h.toBranchFiber hx hx' hg
  have he' (A : Finset Label) (hh : Hamiltonian (repeated A u U)) :
      Hamiltonian (repeated A t (t i)) := by
    have hu' : φ ∘ repeated A u U = repeated A t (t i) := by
      funext l
      by_cases hl : l ∈ A <;> simp [repeated,hl,← hu,hφ]
    exact hu' ▸ hh.map φ
  have hs := b.small
  rcases hb' with h₁|h₂
  · have hy := he' _ h₁
    have he := repeated_minimum hi hn h.inj hy
    exact (four_obstruction hf h.inj (le_antisymm hs he) hi hy).elim
  have hy := he' _ h₂
  have hr : repeated b.Aᶜ t (t i) = repeated (b.Aᶜ.erase i) t (t i) := by
    funext l
    by_cases hl : l = i
    · subst l; simp [repeated]
    simp [repeated,hl]
  rw [hr] at hy
  have hg := card_pos.mpr hn
  have hm' : (b.Aᶜ.erase i).card = 7-b.A.card-1 := by
    rw [card_erase_of_mem (mem_compl.mpr hi),card_compl];rfl
  have hl : (b.Aᶜ.erase i).card ≠ 3 := fun hh =>
    four_obstruction hf h.inj hh (notMem_erase _ _) hy
  exact ⟨_,notMem_erase _ _,by omega,hy⟩

end Septic
