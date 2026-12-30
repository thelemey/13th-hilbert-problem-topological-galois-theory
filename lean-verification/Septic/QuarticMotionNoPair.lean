import Septic.QuarticMotionTheoremTwo

/-! Записка 62. §1. Коэффициенты не алгебраичны одновременно над полем одной пары даже после расширения. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open IntermediateField
variable {K E : IntermediateField k M} {L : IntermediateField K M} {a b z u v : M}
variable [CharZero k] [CharZero M] [IsAlgClosed k]

variable {N : Type} [Field N] [Algebra k N]

theorem Setting.no_pair (s : Setting E a b z x) (hu : u ∈ E) (hv : v ∈ E) (hw : w ∈ E)
    (hr : affRank k (values x (quartic u v w)) 0 1 ≤ 2)
    (f : M →ₐ[k] N) (F : IntermediateField k N) (ht : Algebra.trdeg k F ≤ 2) :
    ∃ i, Transcendental F (f (![u,v,w] i)) := by
  by_contra h
  have ha (i : Fin 3) : IsAlgebraic F (f (![u,v,w] i)) :=
    Classical.byContradiction fun hi => h ⟨i,hi⟩
  let T := algebraicClosure F N
  letI : FaithfulSMul F T :=
    (faithfulSMul_iff_algebraMap_injective F T).mpr (algebraMap F T).injective
  let g (i : Fin 3) : T := ⟨_,mem_algebraicClosure_iff.mpr (ha i)⟩
  have hi : AlgebraicIndependent k g := AlgebraicIndependent.of_comp (T.restrictScalars k).val
    ((s.theorem_two hu hv hw hr).map' (f:=f) f.injective)
  have he := hi.cardinalMk_le_trdeg
  rw [← trdeg_add_eq k F,trdeg_eq_zero (R:=F),add_zero,Cardinal.mk_fin] at he
  have hh := he.trans ht
  norm_num at hh

theorem Setting.no_two_arguments (s : Setting E a b z x) (hu : u ∈ E) (hv : v ∈ E)
    (hw : w ∈ E) (hr : affRank k (values x (quartic u v w)) 0 1 ≤ 2)
    (f : M →ₐ[k] N) (p q : N) :
    ∃ i, Transcendental (adjoin k (Set.range ![p,q])) (f (![u,v,w] i)) := by
  apply s.no_pair hu hv hw hr f
  simpa only [Cardinal.mk_fin,Nat.cast_ofNat] using trdeg_generators k ![p,q]

end Septic.QuarticMotion
