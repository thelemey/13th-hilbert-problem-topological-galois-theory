import Septic.TorusDiagonal
import Septic.TorusGaloisCost

/-! Записка 57. §§2,4. Общее препятствие от диагонализируемой подгруппы и её сопряжений. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable [IsAlgClosed k] [CharZero k] [CharZero Ω]

theorem diagonal_cost [FiniteDimensional K Ω] [IsGalois K Ω]
    (he : K ≤ E) (hr : Route E F u) {p : Fin r → Fin n}
    (hi : AlgebraicIndependent k y) (hk : K ≤ generated k y)
    (hl : ∀ τ : Ω ≃ₐ[K] Ω, ∀ i, τ (y (p i)) ∈ F) (hu : Diagonal K y p) :
    2 ^ (r-u.sum) ∣ Descent.extensionDegree K E := by
  letI : Algebra.IsAlgebraic (generated k y) Ω :=
    ⟨fun z => transport_algebraic (RingHom.id Ω)
      (fun a : K => algebraic_mem_of (hk a.property)) (Algebra.IsAlgebraic.isAlgebraic (R:=K) z)⟩
  have hn (i) : y i ≠ 0 := by
    intro he'
    apply hi.transcendental i
    rw [he']
    exact isAlgebraic_zero
  obtain ⟨V,j,hc,hv⟩ := monomial_place hi
  letI : Algebra k (Resid V) := j.toAlgebra
  have h₂ : (2 : Resid V) ≠ 0 := by
    rw [← map_ofNat j 2]
    exact (map_ne_zero _).mpr (by norm_num)
  let I := inertia V (overBase K)
  let S := (generated K (fun i => y i ^ 2)).fixingSubgroup
  let J := I ⊓ S
  let σ := (overBase K).comp J.subtype
  have ht : Inertial V ((overBase K).comp I.subtype) :=
    inertial_of_all_residues hc (all_residues hc hn hv)
  have ha : Inertial V σ := fun g => ht ⟨_,g.property.1⟩
  have hs (g : J) (i) : σ g (y (p i) ^ 2) = y (p i) ^ 2 :=
    (mem_fixingSubgroup_iff _ _).mp g.property.2 _ (inside K (fun i => y i ^ 2) (p i)).property
  have hb (b : Bits r) : ∃ g : J, ∀ i, σ g (y (p i)) = signed (b i) (y (p i)) := by
    obtain ⟨g,hg,hb⟩ := diagonal_lift hc hn hv hk hu b
    exact ⟨⟨g,hg⟩,hb⟩
  obtain ⟨π,hπ⟩ := projection_signs (y:=y ∘ p) (fun i => hn (p i)) hs hb
  refine galois_cost (constants_unit hc) h₂ ha π (AlgHom.id k Ω) J.subtype
    (fun g a => rfl) he hr ?_
  intro τ g hg
  funext i
  have hh : σ g (τ (τ.symm (y (p i)))) = τ (τ.symm (y (p i))) := hg _ (hl τ.symm i)
  rw [τ.apply_symm_apply] at hh
  apply signed_injective _ (hn (p i))
  change signed (π.p g i) ((y ∘ p) i) = signed 0 (y (p i))
  rw [← hπ,Function.comp_apply,hh]
  simp [signed]

end Septic.Torus
