import Septic.QuarticMotionGeneralJets
import Septic.QuarticMotionMarkedLimit
import Septic.QuarticMotionJetRank
import Septic.QuarticMotionOriginal

/-! Записка 62. §§1,6. Алгебраическая независимость трёх коэффициентов при исходных гипотезах. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open IntermediateField
variable {K E : IntermediateField k M} {L : IntermediateField K M} {a b z u v : M}
variable [CharZero k] [CharZero M] [IsAlgClosed k]

theorem theorem_two (hf : Family k 7 3 (septic a b z)) (hx : RootLabels a b z x)
    (hg : Realizes k (values x (quartic u v w)))
    (hy : Function.Injective (values x (quartic u v w)))
    (ht : 2 ≤ affRank k (values x (quartic u v w)) 0 1)
    (hd : D ≠ 0) (hs : ∀ l, D (normed (values x (quartic u v w)) 0 1 l) = 0) :
    AlgebraicIndependent k ![u,v,w] := by
  have hi : (0 : Label) ≠ 1 := by decide
  obtain ⟨V,ρ,t,p,hρ,he,hl⟩ := marked_limit hf hx hd hy hs hi
  letI : CharZero (Resid V) := residue_charZero ρ
  letI : Algebra k (Resid V) := (ρ.comp (algebraMap k (constants D))).toAlgebra
  let σ : constants D →ₐ[k] Resid V := ⟨ρ,fun _ => rfl⟩
  obtain ⟨c,d,b',e,_,_,_,_,hb,_,_,_,_,_,hu,_⟩ :=
    hl.general_jets hx hi he σ hρ hg hy ht hs
  exact jet_independent hl.base hb hu

theorem Setting.theorem_two (s : Setting E a b z x) (hu : u ∈ E) (hv : v ∈ E) (hw : w ∈ E)
    (hr : affRank k (values x (quartic u v w)) 0 1 ≤ 2) :
    AlgebraicIndependent k ![u,v,w] := by
  obtain ⟨hg,hy⟩ := s.outputs hu hv hw
  obtain ⟨ht,D,hd,hs⟩ := s.rank_two hu hv hw hr
  exact QuarticMotion.theorem_two s.family s.labels hg hy ht.ge hd hs

theorem Setting.coefficient_dimension (s : Setting E a b z x) (hu : u ∈ E) (hv : v ∈ E)
    (hw : w ∈ E) (hr : affRank k (values x (quartic u v w)) 0 1 ≤ 2) :
    Algebra.trdeg k (adjoin k (Set.range ![u,v,w])) = 3 := by
  rw [independent_trdeg (s.theorem_two hu hv hw hr),Cardinal.mk_fin]
  norm_num

end Septic.QuarticMotion
