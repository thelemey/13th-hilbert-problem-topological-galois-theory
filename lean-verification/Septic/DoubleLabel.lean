import Septic.MarkedGroups

/-! Записка 46. Для фиксированной пропущенной метки стабилизатор
переносит удвоение на каждую из оставшихся шести. -/
namespace Septic
open Polynomial Finset IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : Label → M}
    {a b : M} {i j l : Label} {A : Finset Label}

def duplicate (t : Label → M) (l i : Label) (m : Label) := if m = l then t i else t m

omit [Field M] in
theorem repeated_duplicate (ha : A.card = 5) (hi : i ∉ A) :
    ∃ l, l ≠ i ∧ repeated A t (t i) = duplicate t l i := by
  have hc : ((insert i A)ᶜ).card = 1 := by
    rw [card_compl,card_insert_of_notMem hi,ha]
    decide
  obtain ⟨l,hl⟩ := card_eq_one.mp hc
  have he (m) : m = l ↔ m ≠ i ∧ m ∉ A := by
    rw [← mem_singleton,← hl,mem_compl,mem_insert,not_or]
  refine ⟨l,((he l).mp rfl).1,funext fun m => ?_⟩
  by_cases hm : m = i
  · subst m; simp [repeated,duplicate,hi]
  by_cases hm' : m ∈ A <;> simp [repeated,duplicate,he m,hm,hm']

theorem duplicate_move (r : Realizes k t) (h : Hamiltonian (duplicate t l i))
    (hi : i ≠ l) (hj : j ≠ l) : Hamiltonian (duplicate t l j) := by
  obtain ⟨g,hg,hg'⟩ := move_marked_labels (by decide : 1 ≤ 3) (card_singleton l)
    (card_singleton l) (by simpa using hi) (by simpa using hj)
  have hl : g • l = l := by simpa [shiftLabels] using hg'
  obtain ⟨σ,hσ⟩ := r g
  let f := σ.toRingEquiv.toRingHom
  have he : (f ∘ duplicate t l i) ∘ g.val.symm = duplicate t l j := by
    funext m
    have hh : g.val.symm m = l ↔ m = l := by
      rw [g.val.symm_apply_eq,show g.val l = l from hl]
    simp only [Function.comp_apply,duplicate,hh,apply_ite f]
    have he' : g • g.val.symm m = m := g.val.apply_symm_apply m
    change (if m = l then σ (t i) else σ (t (g.val.symm m))) = _
    rw [hσ,hσ,hg,he']
  obtain ⟨_,a,b,c,d,hd,hn,hx,_⟩ := h.map f
  have hu : ProjectivePair (f ∘ duplicate t l i) (fractional a b c d ∘ (f ∘ duplicate t l i)) :=
    ProjectivePair.fraction hd hn (fun _ => rfl)
  rw [← he]
  exact (hu.reindex g.val.symm).hamiltonian (hx.permute _)

theorem duplicate_normalize (ht : Set.InjOn t {m | m ≠ l}) (h : Hamiltonian (duplicate t l i)) :
    ∃ (x : Label → M) (j : Label), j ≠ i ∧ j ≠ l ∧
      ProjectivePair (duplicate t l i) x ∧ Hamilton x ∧ x j = 1 := by
  obtain ⟨_,a,b,c,d,hd,hn,hx,_⟩ := h
  let y := fractional a b c d ∘ duplicate t l i
  have he : ProjectivePair (duplicate t l i) y := ProjectivePair.fraction hd hn (fun _ => rfl)
  have hj : ∃ j, j ≠ i ∧ j ≠ l ∧ y j ≠ 0 := by
    by_contra! hh
    have hv : ∀ i l : Label, ∃ m n, m ≠ i ∧ m ≠ l ∧ n ≠ i ∧ n ≠ l ∧ m ≠ n := by decide
    obtain ⟨m,n,hm,hm',hn',hn'',hmn⟩ := hv i l
    have hu := fractional_difference (A := a) (B := b) (hn m) (hn n)
    have hz : y m = y n := (hh m hm hm').trans (hh n hn' hn'').symm
    unfold y at hz
    simp only [Function.comp_apply] at hz
    rw [hz,sub_self,mul_zero] at hu
    have hg := sub_eq_zero.mp ((mul_eq_zero.mp hu.symm).resolve_left hd)
    simp only [duplicate,if_neg hm',if_neg hn''] at hg
    exact hmn (ht hm' hn'' hg)
  obtain ⟨j,h₁,h₂,h₃⟩ := hj
  have hf : ProjectivePair y (fun m => (y j)⁻¹*y m) :=
    ⟨(y j)⁻¹,0,0,1,by simpa using inv_ne_zero h₃,fun m => by simp⟩
  exact ⟨_,j,h₁,h₂,he.trans hf,hx.scale _,inv_mul_cancel₀ h₃⟩

end Septic
