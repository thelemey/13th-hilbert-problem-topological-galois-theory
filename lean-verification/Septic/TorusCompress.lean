import Septic.TorusSubstitution
import Septic.TorusInterpolation

/-! Записка 57. §4. Спуск алгебры к полю коэффициентов нового уравнения. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}

open Polynomial

theorem over_field {C : Type} [Field C] [Algebra C Ω] (p : Polynomial Ω)
    (h : ∀ i, ∃ a : C, algebraMap C Ω a = p.coeff i) :
    ∃ q : Polynomial C, q.map (algebraMap C Ω) = p :=
  (lifts_iff_set_range _).mp ((lifts_iff_coeff_lifts _).mpr h)

open scoped TensorProduct

theorem substitution_model {B C : Type} [Field B] [Field C] [Algebra B C] [Algebra B Ω]
    [Algebra C Ω] [IsScalarTower B C Ω] {p : Polynomial C} {q : Polynomial B}
    (hp : p.map (algebraMap C Ω) = pointsPolynomial univ x)
    (hq : q.map (algebraMap B Ω) = pointsPolynomial univ y)
    (hi : Function.Injective x) (P : Polynomial C) (h : ∀ i, aeval (y i) P = x i) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra B R) (_ : Module.Finite B R),
      Nonempty (C ⊗[B] R ≃ₐ[C] AdjoinRoot p) :=
  ⟨AdjoinRoot q,inferInstance,inferInstance,(sample_size hq).1,substitution hp hq hi P h⟩

theorem compress (he : unorderedField k x ≤ E) (hi : Function.Injective x)
    (hy : unorderedField k y ≤ E)
    {d : ℕ} (ht : Algebra.trdeg k (unorderedField k y) ≤ d)
    {r : Polynomial Ω} (hr : ∀ j, r.coeff j ∈ E) (hx : ∀ i, r.eval (y i) = x i) :
    Descends E x d := by
  let D := restrict hy
  obtain ⟨p,hp⟩ := over_field (C:=E) (pointsPolynomial univ x)
    (fun j => ⟨⟨_,he (subset_adjoin k _ (Set.mem_range_self j))⟩,rfl⟩)
  have hw (j) : ∃ a : D, algebraMap D Ω a = (pointsPolynomial univ y).coeff j := by
    have hm : (pointsPolynomial univ y).coeff j ∈ unorderedField k y :=
      subset_adjoin k _ (Set.mem_range_self j)
    let b : E := ⟨_,hy hm⟩
    exact ⟨⟨b,(mem_restrict hy _).mpr hm⟩,rfl⟩
  obtain ⟨q,hq⟩ := over_field _ hw
  obtain ⟨P,hP⟩ := over_field (C:=E) r (fun j => ⟨⟨_,hr j⟩,rfl⟩)
  refine ⟨p,hp,D,?_,substitution_model hp hq hi P ?_⟩
  · rwa [← (restrict_algEquiv hy).trdeg_eq]
  intro i
  rw [← eval_map_algebraMap,hP,hx]

end Septic.Torus
