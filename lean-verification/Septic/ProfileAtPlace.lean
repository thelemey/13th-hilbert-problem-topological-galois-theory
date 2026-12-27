import Septic.RecenterOrder
import Septic.FiniteSupport

/-! Записка 45. Локальные утверждения без каких-либо условий
на полюса или рациональность квадратного корня масштаба. -/
namespace Septic
open Finset
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {y t : Label → M} {p q s : M}
    {k : Type} [Field k] [CharZero k] [Algebra k M] {D : IntermediateField k M}

theorem BranchFiber.off_diag (h : BranchFiber y t p q s)
    (hd : ∀ a ∈ D, a ∈ v.valuationSubring) (ht : ∀ i, t i ∈ D)
    (ho : diagonalOrder v p q = 0) (T : LabelSet 3) :
    tripleOrder v t (fiberVector y t q) T = 0 := by
  obtain ⟨l,_,z,hz⟩ := h.recenter hd ht
  rw [← hz.triple]
  exact hz.finite.off_diag (hz.diag.trans ho) T

def HasHamilton (y : Label → M) : Prop :=
  ∃ x, Hamilton x ∧ (∃ i, x i ≠ 0) ∧ ProjectivePair x y

structure ProfileAt (v : Valuation M ℤᵐ⁰) (y t : Label → M) (p q : M)
    (d : SignProfile) : Prop where
  intrinsic : IntrinsicProfile v y t p d
  weight : d.LocalWeight (diagonalOrder v p q) (oddCount v t p)
    (tripleWeight v t (fiberVector y t q))
  exclusion : HasHamilton y → ¬ d.markedLow 3

theorem FiniteFiber.profile [CharZero M] (h : FiniteFiber v y t p q s)
    (hd : ∀ a ∈ D, a ∈ v.valuationSubring) (ht : ∀ i, t i ∈ D)
    (hf : FreeCross k t) (ho : 0 < diagonalOrder v p q) :
    ∃ d, ProfileAt v y t p q d := by
  obtain ⟨u,U,r,d,H⟩ := h.on_diag ho
  obtain ⟨hi,_,hu⟩ := free_reduction hd ht h.inj hf H.labels
  letI : CharZero (Resid v.valuationSubring) := residue_charZero (algebraMap k _)
  refine ⟨d,H.intrinsic h.toBranchFiber,?_,?_⟩
  · rw [h.diag]
    exact H.local_weight h.minimum h.left
  · rintro ⟨x,hx,hx',he⟩ ⟨hm,hc⟩
    obtain ⟨i,hi'⟩ := Option.ne_none_iff_exists'.mp hm
    have hh := (H.marked i).mp hi'
    subst U
    exact balanced_exclusion h.toBranchFiber hx hx' he H.labels hi hu hc
      (d.outside i hi') H.left H.right H.scale H.values

theorem BranchFiber.profile [CharZero M] (h : BranchFiber y t p q s)
    (hd : ∀ a ∈ D, a ∈ v.valuationSubring) (ht : ∀ i, t i ∈ D)
    (hf : FreeCross k t) (ho : 0 < diagonalOrder v p q) :
    ∃ d, ProfileAt v y t p q d := by
  obtain ⟨l,hl,z,hz⟩ := h.recenter hd ht
  have ht' : ∀ i, (recipAt l ∘ t) i ∈ D := fun i => D.inv_mem (D.sub_mem (ht i) hl)
  obtain ⟨d,H⟩ := hz.finite.profile hd ht' (hf.projective (recip_projective hz.ht))
    (hz.diag.symm ▸ ho)
  refine ⟨d,hz.intrinsic H.intrinsic,?_,?_⟩
  · rw [← hz.diag,← hz.odd,← hz.weight]
    exact H.weight
  · rintro ⟨x,hx,hx',he⟩
    exact H.exclusion ⟨x,hx,hx',he.trans (inv_roots_projective (chart_ne hz.lq) hz.nz)⟩

end Septic
