import Septic.CostDecomposition
import Septic.CostFixed

/-! Записка 60. §2. Проекция группы разложения на диагональную подгруппу над произвольным расширением Галуа. -/
namespace Septic.Cost
open Finset Torus Descent IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {K E : IntermediateField k Ω}
    {U A : Type} [Group U] [CommGroup A] {d : ℕ}
variable {P : Type} [Field P] [Algebra k P] {τ : A →* (P ≃ₐ[k] P)}
    {j : P →ₐ[k] Ω} {n : ℕ} {x : Fin n → P} [IsGalois K Ω]

theorem absolute_projection [IsAlgClosed k] [CharZero k]
    (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective τ) (hd : Diagonal τ x)
    (hk : K ≤ j.fieldRange) (hs : ∀ a b, j b ∈ K → τ a b = b) :
    ∃ (V : ValuationSubring Ω) (U : Subgroup (Ω ≃ₐ[K] Ω)) (π : U →* A),
      ConstantUnits k V ∧ Inertial V ((overBase K).comp U.subtype) ∧
      Function.Surjective π ∧ (∀ g : U, ∀ b, g.val (j b) = j (τ (π g) b)) ∧
      ∀ g, g ∈ U ↔ g ∈ absoluteDecomposition K V ∧ ∃ a : A, ∀ b, g (j b) = j (τ a b) := by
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
  let I := absoluteDecomposition K V
  have hI : Inertial V ((overBase K).comp I.subtype) :=
    decomposition_inertial hc (all_residues hc hn hv)
  let J := pairs ((overBase K).comp I.subtype) τ j
  let f := I.subtype.comp ((MonoidHom.fst I A).comp J.subtype)
  let U := f.range
  have he (g) : g ∈ U ↔ g ∈ I ∧ ∃ a, ∀ b, g (j b) = j (τ a b) := by
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u.val.1.property,u.val.2,u.property⟩
    rintro ⟨h,a,ha'⟩
    exact ⟨⟨(⟨g,h⟩,a),ha'⟩,rfl⟩
  choose p hp using fun g : U => ((he _).mp g.property).2
  have hu' (g : U) (a : A) (ha' : ∀ b, g.val (j b) = j (τ a b)) : p g = a :=
    hu (AlgEquiv.ext fun b => j.injective ((hp g b).symm.trans (ha' b)))
  let π : U →* A := {
    toFun := p
    map_one' := hu' 1 1 (fun _ => by rw [map_one];rfl)
    map_mul' := fun g u => hu' (g*u) (p g*p u) (fun b => by
      rw [Subgroup.coe_mul,AlgEquiv.mul_apply,hp u,hp g,map_mul,AlgEquiv.mul_apply]) }
  refine ⟨V,U,π,constants_unit hc,fun g => hI ⟨_,((he _).mp g.property).1⟩,?_,hp,he⟩
  obtain ⟨q,hq,hpow⟩ := hd
  intro a
  obtain ⟨g,hg'⟩ := extend_action hk (τ a) (hs a)
  have hh (i) : overBase K g (y i ^ q) = y i ^ q := by
    change g (j (x i) ^ q) = j (x i) ^ q
    rw [← map_pow,hg',hpow]
  have hz (z) (hm : z ∈ extendScalars hg) (hr : Reduces V z 0) : Reduces V (g z) 0 := by
    change Reduces V (overBase K g z) 0
    rw [reduces_zero_iff,rational_value_pow hq (constants_unit hc) hn hv hh hm]
    exact reduces_zero_iff.mp hr
  obtain ⟨s,hse⟩ := decomposition_lift hc (extendScalars hg) g hz
  have hm (b) : s.val (j b) = j (τ a b) := by
    apply (hse _ _).trans (hg' b)
    change j b ∈ generated k y
    rw [field_range j ht]
    exact ⟨b,rfl⟩
  exact ⟨⟨s.val,(he _).mpr ⟨s.property,a,hm⟩⟩,hu' _ a hm⟩

end Septic.Cost
