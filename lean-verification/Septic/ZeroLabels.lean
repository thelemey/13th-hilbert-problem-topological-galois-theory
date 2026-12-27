import Septic.ZeroPole

/-! Записка 46. На семёрке различных точек не более пяти
меток допускают гамильтонову координату с нулём в этой метке.
Для точного действия A₇ ни одной такой метки нет. -/
namespace Septic
open Finset Polynomial
variable {M : Type} [Field M] {t x : Label → M} {i : Label}

theorem Hamilton.permute (h : Hamilton t) (σ : Equiv.Perm Label) : Hamilton (t ∘ σ) := by
  exact ⟨(Equiv.sum_comp σ t).trans h.1,(Equiv.sum_comp σ (fun j => t j^2)).trans h.2.1,
    (Equiv.sum_comp σ (fun j => t j^3)).trans h.2.2⟩

theorem ProjectivePair.reindex (h : ProjectivePair x t) (f : Label → Label) :
    ProjectivePair (x ∘ f) (t ∘ f) := by
  obtain ⟨a,b,c,d,hd,he⟩ := h
  exact ⟨a,b,c,d,hd,fun j => he (f j)⟩

theorem HamiltonZero.permute (σ : Equiv.Perm Label) (h : HamiltonZero t (σ i)) :
    HamiltonZero (t ∘ σ) i := by
  obtain ⟨X,hX,hx,he⟩ := h
  exact ⟨_,hX.reindex σ,hx.permute σ,he⟩

theorem zero_labels [CharZero M] (ht : Function.Injective t)
    (B : Finset Label) (hb : ∀ i ∈ B, HamiltonZero t i) : B.card ≤ 5 := by
  classical
  by_cases hn : B.Nonempty
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨x,he,hx,hi'⟩ := hb i hi
    have hu := he.injective ht
    let P := hessian7 (sevenPolynomial x)
    have hh (j) (hj : j ∈ B.erase i) : ∃ z, eval z P = 0 ∧ eval z (derivative P) = 0 ∧
        7*(z-x j)⁻¹ = ∑ l, (z-x l)⁻¹ := by
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      exact ((hb j hj).pullback he.symm).finite_pole hx
        ((hu.ne hne).trans_eq hi')
    choose! z hz using hh
    have hin : Set.InjOn z (↑(B.erase i)) := by
      intro j hj l hl hjl
      have ha := (hz j hj).2.2
      rw [hjl] at ha
      have he := mul_left_cancel₀ (by norm_num : (7:M) ≠ 0)
        (ha.trans (hz l hl).2.2.symm)
      exact hu (sub_right_inj.mp (inv_injective he))
    have hc := double_roots_bound (hessian_not_zero hu) ((B.erase i).image z) (by
      intro p hp
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      exact ⟨(hz j hj).1,(hz j hj).2.1⟩)
    rw [card_image_of_injOn hin,card_erase_of_mem hi] at hc
    have hd := hamilton_hessian hx
    omega
  · rw [not_nonempty_iff_eq_empty.mp hn];decide

theorem no_zero_label {k : Type} [Field k] [Algebra k M] [CharZero M]
    (r : Realizes k t) (hi : Function.Injective t) (i : Label) : ¬ HamiltonZero t i := by
  intro he
  have hh (j : Label) (_ : j ∈ univ) : HamiltonZero t j := by
    obtain ⟨g,hg⟩ := moveLabel i j
    obtain ⟨σ,hσ⟩ := r g
    have ha := he.map σ.toRingEquiv.toRingHom
    have hu : (σ.toRingEquiv.toRingHom ∘ t) ∘ g.val.symm = t := by
      funext l
      exact (hσ (g.val.symm l)).trans (congrArg t (g.val.apply_symm_apply l))
    have hv : g.val.symm j = i := g.val.symm_apply_eq.mpr hg.symm
    rw [← hu]
    exact HamiltonZero.permute _ (hv.symm ▸ ha)
  exact (by decide : ¬(univ : Finset Label).card ≤ 5) (zero_labels hi univ hh)

end Septic
