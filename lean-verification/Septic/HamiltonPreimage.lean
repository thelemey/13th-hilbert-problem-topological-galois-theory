import Septic.IndependentBranches
import Septic.BranchExclusion
import Septic.HamiltonImage

/-! Записка 44, теорема 1. Обе ориентации квадратичной стрелки.
Разрешаются произвольные коэффициенты в алгебраически замкнутом поле
и дополнительные проективные замены с обеих сторон. -/
namespace Septic
variable {k M : Type} [Field k] [CharZero k] [Field M] [CharZero M] [IsAlgClosed M]
    [Algebra k M] {x t : Label → M} {a b c : M}

theorem hamilton_preimage (ht : Function.Injective t) (hx : Function.Injective x)
    (hh : Hamilton x) (hr : 3 ≤ crossRank k x) (h : QuadMap x t) :
    2 ≤ crossRank k t := by
  by_contra hl
  let D := crossField k t
  have hd : Algebra.trdeg k D ≤ 1 := rank_at_most_one hl
  have hn : ∃ i, x i ≠ 0 := by
    by_contra! hz
    exact hx.ne (by decide : (0 : Label) ≠ 1) ((hz 0).trans (hz 1).symm)
  obtain ⟨u,hu,ho⟩ := finite_frame k ht
  obtain ⟨p,q,y,hp,hq,hg,hy⟩ := independent_branches
    (h.post ho) (D := D) (fun i => (u i).property) (ho.injective ht) hd hr
  exact branch_exclusion hu hp hq hy hg hh hn

theorem hamilton_bound (ht : Function.Injective t) (hx : Function.Injective x)
    (hh : Hamiltonian x) (hr : 3 ≤ crossRank k x) (h : QuadMap x t ∨ QuadMap t x) :
    2 ≤ crossRank k t := by
  obtain ⟨_,u,v,w,z,he,hn,hu,_⟩ := hh
  have hg := ProjectivePair.fraction (x := fractional u v w z ∘ x) he hn (fun i => rfl)
  have he' : crossRank k (fractional u v w z ∘ x) = crossRank k x := by
    unfold crossRank crossField
    rw [hg.normalized_eq]
  rw [← he'] at hr
  rcases h with ha|ha
  · exact hamilton_preimage ht (hg.injective hx) hu hr (ha.pre hg.symm)
  · exact hamilton_image ht (hg.injective hx) hu hr (ha.post hg)

theorem septic_quadratic_bound (hi : AlgebraicIndependent k ![a,b,c])
    (hx : RootLabels a b c x) (hm : Algebra.trdeg k M = 3)
    (ht : Function.Injective t) (h : QuadMap x t ∨ QuadMap t x) :
    2 ≤ crossRank k t := by
  rcases h with h|h
  · exact hamilton_preimage ht hx.inj (septic_hamilton hx) (septic_crossRank hi hx hm).ge h
  · exact septic_image hi hx hm ht h

theorem septic_square_bound (hi : AlgebraicIndependent k ![a,b,c])
    (hx : RootLabels a b c x) (hm : Algebra.trdeg k M = 3)
    (h : ProjectivePair x t) (ht : Function.Injective (fun i => t i^2)) :
    2 ≤ crossRank k (fun i => t i^2) :=
  septic_quadratic_bound hi hx hm ht (.inl ((QuadMap.square t).pre h))

end Septic
