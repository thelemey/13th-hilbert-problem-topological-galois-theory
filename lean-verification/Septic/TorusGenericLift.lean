import Septic.TorusTransport
import Septic.TorusWeight

/-! Записка 57. §5. Продолжение отождествления независимых корней на конечное поле башни. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {M : Type} [Field M] [Algebra k M] {z : Fin n → M}

open Descent

theorem independent_hom (hi : AlgebraicIndependent k x) (hj : AlgebraicIndependent k z) :
    ∃ j : generated k x →ₐ[k] M, ∀ i, j (inside k x i) = z i := by
  let e := hi.aevalEquivField.symm.trans hj.aevalEquivField
  refine ⟨(generated k z).val.comp e.toAlgHom,fun i => ?_⟩
  let p := MvPolynomial.X (R:=k) i
  let w := algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) p
  have ha : hi.aevalEquivField w = inside k x i := Subtype.ext
    ((hi.aevalEquivField_algebraMap_apply_coe p).trans (MvPolynomial.aeval_X _ _))
  have hb : (hj.aevalEquivField w).val = z i :=
    (hj.aevalEquivField_algebraMap_apply_coe p).trans (MvPolynomial.aeval_X _ _)
  change (e (inside k x i)).val = _
  rw [← ha,show e (hi.aevalEquivField w) = hj.aevalEquivField w by simp [e],hb]

theorem lift_extension [IsAlgClosed M] {B T : Type} [Field B] [Field T]
    [Algebra k B] [Algebra B T] [Algebra k T] [IsScalarTower k B T]
    [FiniteDimensional B T] (j : B →ₐ[k] M) :
    ∃ f : T →ₐ[k] M, ∀ b : B, f (algebraMap B T b) = j b := by
  letI : Algebra B M := j.toRingHom.toAlgebra
  letI : IsScalarTower k B M := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  let f : T →ₐ[B] M := IsAlgClosed.lift
  exact ⟨f.restrictScalars k,f.commutes⟩

theorem Route.extend_independent [IsAlgClosed M] (hr : Route K E u)
    (hi : AlgebraicIndependent k x) (hj : AlgebraicIndependent k z) (hk : K ≤ generated k x)
    (hx : ∀ i, x i ∈ E) :
    ∃ j : E →ₐ[k] M, ∀ i, j ⟨x i,hx i⟩ = z i := by
  let B := generated k x
  have hl : B ≤ E := adjoin_le_iff.mpr (Set.range_subset_iff.mpr hx)
  have he := hr.degree
  rw [← degree_mul hk hl,degree_eq hl] at he
  have hd : 0 < Module.finrank B (extendScalars hl) := Nat.pos_of_mul_pos_left he
  letI : FiniteDimensional B (extendScalars hl) := FiniteDimensional.of_finrank_pos hd
  obtain ⟨j,hj⟩ := independent_hom hi hj
  obtain ⟨f,hf⟩ := lift_extension (T:=extendScalars hl) j
  exact ⟨f,fun i => (hf (inside k x i)).trans (hj i)⟩

end Septic.Torus
