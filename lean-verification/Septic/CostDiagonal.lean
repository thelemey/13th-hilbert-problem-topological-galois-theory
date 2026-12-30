import Septic.CostPairs

/-! Записка 60. §2. Получение проекции инерции из диагонального действия с произвольным показателем. -/
namespace Septic.Cost
open Torus Descent Finset IntermediateField
open scoped Classical IntermediateField
variable {A : Type} [CommGroup A] [Finite A] {G : Type} [Group G] [Finite G]
    {k Ω P : Type} [Field k] [Field Ω] [Field P] [Algebra k Ω] [Algebra k P]
    {K E F : IntermediateField k Ω} {u : List ℕ}
    {n : ℕ} {x : Fin n → P} {j : P →ₐ[k] Ω} {τ : A →* (P ≃ₐ[k] P)}

variable [CharZero k] [IsAlgClosed k]

def Diagonal (τ : A →* (P ≃ₐ[k] P)) (x : Fin n → P) : Prop :=
  ∃ q : ℕ, q ≠ 0 ∧ ∀ a i, τ a (x i ^ q) = x i ^ q

theorem diagonal_indices [FiniteDimensional K Ω] [IsGalois K Ω]
    (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective τ) (hd : Diagonal τ x)
    (hk : K ≤ j.fieldRange) (hs : ∀ a b, j b ∈ K → τ a b = b)
    (he : K ≤ E) (hr : Route E F u) (hf : ∀ s : Ω ≃ₐ[K] Ω, ∀ b, s (j b) ∈ F) :
    IndexSum A u.sum (extensionDegree K E) := by
  let y := j ∘ x
  have ha : AlgebraicIndependent k y := (j.algebraicIndependent_iff j.injective).mpr hi
  have hg : K ≤ generated k y := by rw [field_range j ht];exact hk
  letI : Algebra.IsAlgebraic (generated k y) Ω :=
    ⟨fun z => transport_algebraic (RingHom.id Ω)
      (fun a : K => algebraic_mem_of (hg a.property)) (Algebra.IsAlgebraic.isAlgebraic (R:=K) z)⟩
  have hn (i) : y i ≠ 0 := by
    intro hz
    exact ha.transcendental i (by rw [hz];exact isAlgebraic_zero)
  obtain ⟨V,l,hc,hv⟩ := monomial_place ha
  letI : Algebra k (Resid V) := l.toAlgebra
  let I := inertia V (overBase K)
  let σ := (overBase K).comp I.subtype
  have hI : Inertial V σ := inertial_of_all_residues hc (all_residues hc hn hv)
  apply paired_indices (constants_unit hc) hI hu _ he hr hf
  obtain ⟨q,hq,hp⟩ := hd
  intro a
  obtain ⟨g,hg,hb⟩ := inertia_extend hc hk ht hn hv (τ a) (hs a) hq (hp a)
  exact ⟨⟨g,hg⟩,hb⟩

end Septic.Cost
