import Septic.QuarticMotionOriginal
import Septic.QuarticMotionMarkedLimit
import Septic.QuarticMotionProjectionDegree
import Septic.QuarticMotionFormulaNine

/-! Записка 62. §8. Теорема 7 в координатах карты раздувания для любой выбранной пары. -/
namespace Septic.QuarticMotion
open IntermediateField Module Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {E : IntermediateField k M}
    {a b z u v w : M} {x : Label → M}

variable [CharZero k] [CharZero M] [IsAlgClosed k] {i j : Label}

set_option maxHeartbeats 1000000 in
theorem Setting.theorem_seven (s : Setting E a b z x) (hu : u ∈ E) (hv : v ∈ E) (hw : w ∈ E)
    (hr : affRank k (values x (quartic u v w)) 0 1 ≤ 2) (hi : i ≠ j) :
    let K := orientedBase k a b z x
    ∃ (V : ValuationSubring M) (r : k →+* Resid V) (t : Label → k) (p : Fin 3 → k),
      letI : Algebra k (Resid V) := r.toAlgebra
      t i = t j ∧ Limits r x u v w t p ∧
      ∃ (σ : outputField k x u v w →ₐ[k] Resid V) (m n l : Label),
        let R := adjoin k (Set.range (twoRatios (projected r t p σ.toRingHom) m n l))
        let S := adjoin R (Set.range σ)
        PlaneSection V a b z x u v w t p σ m n l ∧
        (S : Set (Resid V)) = Set.range σ ∧ FiniteDimensional R S ∧
        finrank R S ≤ finrank K (adjoin K (Set.range ![u,v,w])) := by
  intro K
  obtain ⟨hg,hy⟩ := s.outputs hu hv hw
  obtain ⟨ht,D,hd,hs⟩ := s.rank_two hu hv hw hr
  obtain ⟨V,ρ,t,p,hρ,he,hl⟩ := marked_limit s.family s.labels hd hy hs hi
  let r := ρ.comp (algebraMap k (constants D))
  letI : CharZero (Resid V) := residue_charZero ρ
  letI : Algebra k (Resid V) := r.toAlgebra
  obtain ⟨σ,m,n,l,h⟩ := hl.formula_nine s.labels hi he hρ hg hy ht.ge hs
  refine ⟨V,r,t,p,he,hl,σ,m,n,l,h,?_⟩
  exact s.projection_degree (σ:=σ.toRingHom) hu hv hw h.lower h.upper

end Septic.QuarticMotion
