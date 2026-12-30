import Septic.QuarticMotionExceptionalOrder
import Septic.QuarticMotionTheoremSeven

/-! Записка 62. §8. Теорема 7 с порядком вдоль исключительной плоскости. -/
namespace Septic.QuarticMotion
open IntermediateField Module Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {E : IntermediateField k M}
    {a b z u v w : M} {x : Label → M}

variable [CharZero k] [CharZero M] [IsAlgClosed k] {i j : Label}

set_option maxHeartbeats 1000000 in
theorem Setting.theorem_seven_full (s : Setting E a b z x) (hu : u ∈ E) (hv : v ∈ E) (hw : w ∈ E)
    (hr : affRank k (values x (quartic u v w)) 0 1 ≤ 2) (hi : i ≠ j) :
    let K := orientedBase k a b z x
    ∃ (V : ValuationSubring M) (r : k →+* Resid V) (t : Label → k) (p : Fin 3 → k),
      letI : Algebra k (Resid V) := r.toAlgebra
      t i = t j ∧ Limits r x u v w t p ∧
      ∃ (σ : outputField k x u v w →ₐ[k] Resid V) (m n l : Label),
        let R := adjoin k (Set.range (twoRatios (projected r t p σ.toRingHom) m n l))
        let S := adjoin R (Set.range σ)
        Exceptional V x t m ∧ PlaneSection V a b z x u v w t p σ m n l ∧
        (S : Set (Resid V)) = Set.range σ ∧ FiniteDimensional R S ∧
        finrank R S ≤ finrank K (adjoin K (Set.range ![u,v,w])) := by
  intro K
  obtain ⟨V,r,t,p,he,hl,σ,m,n,l,h,hh⟩ := s.theorem_seven hu hv hw hr hi
  letI : Algebra k (Resid V) := r.toAlgebra
  letI : CharZero (Resid V) := residue_charZero r
  exact ⟨V,r,t,p,he,hl,σ,m,n,l,h.exceptional s.labels hl,h,hh⟩

end Septic.QuarticMotion
