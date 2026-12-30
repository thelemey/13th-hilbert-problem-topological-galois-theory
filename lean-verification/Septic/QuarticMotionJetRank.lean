import Septic.QuarticMotionLiftRatios
import Septic.MotionsStrictReduction
import Septic.MotionsSelectRatios

/-! Записка 62. §§6,7. Три параметра из двух независимых отношений первых приращений. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
open IntermediateField Motions Cardinal
variable {I : Type} {z : I → M} {p : I → k} {b' : I → Resid V} {F : IntermediateField k M}

variable [Algebra k (Resid V)] [CharZero (Resid V)]

theorem jet_rank (h : OverBase V (algebraMap k (Resid V))) (hm : ∀ i, z i ∈ F)
    (hj : ∀ i, Jet (algebraMap k (Resid V)) c (z i) (p i) (b' i))
    (hb : Big k b') : 2 < Algebra.trdeg k F := by
  obtain ⟨w,s,t,hn,hz,hr,hi⟩ := lift_ratios h hm hj hb
  by_contra! ht
  have hd := strict_reduction (x:=w) (t:=t) h hr (ht.trans_lt
    (by simpa using nat_lt_aleph0 2)) hn hz
  rw [independent_trdeg hi,mk_fin] at hd
  exact ht.not_gt (by simpa using hd)

theorem jet_independent {z : Fin 3 → M} {p : Fin 3 → k} {b' : Fin 3 → Resid V}
    (h : OverBase V (algebraMap k (Resid V)))
    (hj : ∀ i, Jet (algebraMap k (Resid V)) c (z i) (p i) (b' i))
    (hb : Big k b') : AlgebraicIndependent k z := by
  have ht := jet_rank (F:=adjoin k (Set.range z)) h
    (fun i => subset_adjoin k _ (Set.mem_range_self i)) hj hb
  rw [← cast_rank] at ht
  have hh : 2 < rank k z := by exact_mod_cast ht
  obtain ⟨e,he⟩ := select_coordinates (I:=Fin 3) (v:=z) (F:=k) (by
    rw [mk_fin,← cast_rank,Nat.cast_le]
    exact hh)
  let g := Equiv.ofBijective e ⟨e.injective,Finite.surjective_of_injective e.injective⟩
  have heq : z ∘ e ∘ g.symm = z := funext fun i => congrArg z (g.apply_symm_apply i)
  rw [← heq]
  exact he.comp g.symm g.symm.injective

end Septic.QuarticMotion
