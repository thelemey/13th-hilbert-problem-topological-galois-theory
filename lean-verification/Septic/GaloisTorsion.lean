import Septic.CompactTorsion
import Septic.FourTorsionPoints
import Septic.NaturalPointMaps
import Septic.FixedWitness
import Mathlib.FieldTheory.Galois.Profinite

/-! Записка 49, §7. Совместное продолжение автоморфизма
A₇-расширения и тождественного действия на 2-примарном
кручении любой короткой кубики над базой. -/
namespace Septic.Deformation
open WeierstrassCurve Affine IntermediateField
open scoped Classical IntermediateField
variable {B M : Type} [Field B] [Field M] [Algebra B M]
    {W : WeierstrassCurve B}

noncomputable def galoisAction (W : WeierstrassCurve B) (M : Type) [Field M] [Algebra B M] :
    Action (M ≃ₐ[B] M) (Points W M) where
  act σ := Point.map σ.toAlgHom
  one P := by cases P <;> rfl
  mul σ τ P := by cases P <;> rfl

variable [IsGalois B M]

theorem closed_value (x : M) : IsClosed {σ : M ≃ₐ[B] M | σ x = x} := by
  have hh := InfiniteGalois.fixingSubgroup_isClosed B⟮x⟯
  rw [fixing_simple] at hh
  exact hh

theorem closed_point (P : Points W M) :
    IsClosed {σ : M ≃ₐ[B] M | (galoisAction W M).act σ P = P} := by
  cases P with
  | zero =>
    convert isClosed_univ (X := M ≃ₐ[B] M) using 1
    exact Set.eq_univ_of_forall fun _ => rfl
  | @some x y h =>
    convert (closed_value (B := B) x).inter (closed_value (B := B) y) using 1
    ext σ
    change Point.map σ.toAlgHom (.some h) = _ ↔ _
    rw [Point.map_some,Point.some.injEq]
    rfl

theorem lift_torsion [CharZero M] (L : IntermediateField B M) [IsGalois B L]
    (π : A7 ≃* (L ≃ₐ[B] L)) (ha : W.a₁ = 0) (hb : W.a₃ = 0) (g : A7) :
    ∃ σ : M ≃ₐ[B] M, σ.restrictNormal L = π g ∧
      ∀ P : Points W M, TwoPrimary P → Point.map σ.toAlgHom P = P := by
  let ρ := AlgEquiv.restrictNormalHom (F := B) (K₁ := M) L
  let f := π.symm.toMonoidHom.comp ρ
  have hf : Function.Surjective f :=
    π.symm.surjective.comp (AlgEquiv.restrictNormalHom_surjective M)
  have hu : (W.baseChange M).a₁ = 0 := by simp [baseChange,WeierstrassCurve.map,ha]
  have hv : (W.baseChange M).a₃ = 0 := by simp [baseChange,WeierstrassCurve.map,hb]
  obtain ⟨ht,hc⟩ := Cubic.two_count hu hv
  have he (σ) : f σ = g ↔ ρ σ = π g := π.symm_apply_eq
  have hg : IsClosed {σ | f σ = g} := by
    simp only [he]
    letI : T2Space (L ≃ₐ[B] L) := krullTopology_t2
    exact isClosed_singleton.preimage (InfiniteGalois.restrictNormalHom_continuous L)
  obtain ⟨σ,hσ,h⟩ := (galoisAction W M).compact_lift f hf ht hc closed_point g hg
  exact ⟨σ,(he σ).mp hσ,h⟩

end Septic.Deformation
