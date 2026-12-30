import Septic.QuarticMotionRegularMix
import Septic.QuarticMotionJetRank

/-! Записка 62. §7. Ранг поля параметров регулярной подстановки. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
open IntermediateField Motions Cardinal
variable {I : Type} {z : I → M} {p : I → k} {b' : I → Resid V} {F : IntermediateField k M}

variable [Algebra k (Resid V)] [CharZero (Resid V)]

theorem mix_rank (h : OverBase V (algebraMap k (Resid V))) (hm : ∀ i, z i ∈ mixRing V c F)
    (hj : ∀ i, Jet (algebraMap k (Resid V)) c (z i) (p i) (b' i))
    (hb : Big k b') : 2 < Algebra.trdeg k F := by
  choose w hw hg using fun i => mix_jet (hm i) (hj i)
  exact jet_rank (z:=w) h hw hg hb

theorem regular_rank {J : Type} {s : J → M} {s' : J → k}
    (h : OverBase V (algebraMap k (Resid V)))
    (hs : ∀ j, Jet (algebraMap k (Resid V)) c (s j) (s' j) 0)
    (hm : ∀ i, RegularMix V F s (z i))
    (hj : ∀ i, Jet (algebraMap k (Resid V)) c (z i) (p i) (b' i))
    (hb : Big k b') : 2 < Algebra.trdeg k F :=
  mix_rank h (fun i => (hm i).mem (fun j => mix_constant F h (hs j))) hj hb

end Septic.QuarticMotion
