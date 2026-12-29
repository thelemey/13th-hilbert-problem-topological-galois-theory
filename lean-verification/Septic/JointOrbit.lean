import Septic.MarkedBlock

/-! Записка 49, §7. Совместное порождение для каждой пары модулей
из одной и той же подготовленной диаграммы. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed Twist Deformation Density
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero k] [CharZero M]
    [IsAlgClosed M] {K E D : IntermediateField k M} {L : IntermediateField K M}
    [IsGalois K L] [IsGalois E M] {x t : Label → M} {U W : Form M} {z : Row M}
    {a b c : M}

def FullOrbits (k : Type) [Field k] [Algebra k M] {x t : Label → M} {U W : Form M}
    {z : Row M} (h : RegularPencil x t U W z) {a b c : M} (hx : RootLabels a b c x) : Prop :=
  ∀ i l : Fin 3, i ≠ l →
    let F := pairBase k (familyJ U W z i) (familyJ U W z l)
    ∃ (p q : F) (P : Label → Points (model p) M) (Q : Label → Points (model q) M),
      IsBlock h hx i p P ∧ IsBlock h hx l q Q ∧ Generates (fourteen P Q)

set_option maxHeartbeats 850000 in
theorem Prepared.full_orbits (h : Prepared D x t U W z)
    (hx : RootLabels a b c x) (hm : Algebra.trdeg k M = 3)
    (hc : ConjugatePairs E x t)
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L) (hρ : PermutesSeven ρ y)
    (hy : L.val ∘ y = x) (s : FullStage L E)
    (hind : IndependentMarks k h.regular hx) :
    FullOrbits k h.regular hx := by
  intro i l hil F
  obtain ⟨p,P,hP⟩ := h.block hx hm hc ρ y hρ hy s hind i l i hil (Or.inl rfl)
  obtain ⟨q,Q,hQ⟩ := h.block hx hm hc ρ y hρ hy s hind i l l hil (Or.inr rfl)
  refine ⟨p,q,P,Q,hP,hQ,?_⟩
  obtain ⟨hp,ha,hb,hu,_⟩ := hP
  obtain ⟨hq,hc',hd,hv,_⟩ := hQ
  obtain ⟨_,hj⟩ := h.full
  obtain ⟨_,ht,hf⟩ := pair_fiber (pair_independent (hj.marked i l i hil)) hm
  obtain ⟨h₁,h₂⟩ := h.class_separated hm i l hil
  exact generate_fourteen ht hf ha hb hc' hd hu hv (h₁ p q hp hq) (h₂ q p hq hp)

end Septic.Diagram
