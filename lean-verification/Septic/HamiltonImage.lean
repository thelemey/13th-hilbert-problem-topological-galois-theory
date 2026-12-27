import Septic.PencilSpike
import Septic.FiniteFrame

/-! Записка 44, теорема 1, вторая строка. Гамильтонова семёрка
ранга не меньше трёх не получается квадратичной стрелкой из семёрки
ранга не выше одного. Объемлющее поле может иметь любой ранг. -/
namespace Septic
variable {k M : Type} [Field k] [CharZero k] [Field M] [CharZero M] [Algebra k M]
    {t x : Label → M} {a b c : M}

theorem rank_at_most_one {r : Cardinal} (h : ¬ 2 ≤ r) : r ≤ 1 := by
  change r ≤ ((1 : ℕ) : Cardinal)
  rw [← Order.lt_succ_iff,Cardinal.succ_natCast]
  norm_num
  exact lt_of_not_ge h

omit [CharZero M] in
theorem hamilton_image (ht : Function.Injective t) (hx : Function.Injective x)
    (hh : Hamilton x) (hr : 3 ≤ crossRank k x) (h : QuadMap t x) :
    2 ≤ crossRank k t := by
  by_contra hl
  let D := crossField k t
  have hd : Algebra.trdeg k D ≤ 1 := rank_at_most_one hl
  have hn : ∃ i, x i ≠ 0 := by
    by_contra! hz
    exact hx.ne (by decide : (0 : Label) ≠ 1) ((hz 0).trans (hz 1).symm)
  obtain ⟨u,hu,ho⟩ := finite_frame k ht
  obtain ⟨a,b,c,d,e,f,hq,he⟩ := h.pre ho.symm
  have hg := pencil_of_quads hq he
  obtain ⟨ha,p,s,hp,hs,hg'⟩ := hg.spike (D := D) (fun i => (u i).property) hd hr hx
  exact spike_excluded hu hp hs hh hn (spike_pair hq he ha hg')

theorem septic_image [IsAlgClosed M] (hi : AlgebraicIndependent k ![a,b,c])
    (hx : RootLabels a b c x) (hm : Algebra.trdeg k M = 3)
    (ht : Function.Injective t) (h : QuadMap t x) :
    2 ≤ crossRank k t :=
  hamilton_image ht hx.inj (septic_hamilton hx) (septic_crossRank hi hx hm).ge h

end Septic
