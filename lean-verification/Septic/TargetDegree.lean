import Septic.AlgebraicTarget

/-! Записка 50. Лемма 2 даёт оценку степени поля всех двойных отношений цели над полем двух источников. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
open Module

variable {F : Type} [Field F] [Algebra F M] [IsAlgClosed M] [CharZero M]

theorem target_degree [CharZero F] [Algebra.IsAlgebraic F M]
    (hs : NoSix t u) (ht : Function.Injective t) (hu : Function.Injective u)
    (hz : Function.Injective z) (hl : QuadMap t z) (hr : QuadMap u z)
    (ht' : ∀ i, t i ∈ Set.range (algebraMap F M))
    (hu' : ∀ i, u i ∈ Set.range (algebraMap F M)) :
    FiniteDimensional F (crossField F z) ∧ finrank F (crossField F z) ≤ 3 := by
  let Y := crossField F z
  letI : IsAlgClosure F M := ⟨inferInstance,inferInstance⟩
  letI : FiniteDimensional F Y :=
    finiteDimensional_adjoin (S := Set.range (normalized z))
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral)
  let n := Fintype.card (Y →ₐ[F] M)
  let e : Fin n ≃ (Y →ₐ[F] M) := (Fintype.equivFin _).symm
  let σ (j) := (e j).liftNormal M
  let Z (j) := σ j ∘ z
  have move {v : Label → M} (hv : ∀ i, v i ∈ Set.range (algebraMap F M))
      (h : QuadMap v z) (j) : QuadMap v (Z j) := by
    have he : (σ j).toRingHom ∘ v = v := by
      funext i
      obtain ⟨a,ha⟩ := hv i
      rw [Function.comp_apply,← ha]
      exact (σ j).commutes a
    have hh := h.map (σ j).toRingHom
    rw [he] at hh
    exact hh
  have norm (j i) (x : Y) (hx : x.val = normalized z i) :
      e j x = normalized (Z j) i := by
    have he : σ j x.val = e j x := (e j).liftNormal_commutes M x
    rw [← he,hx]
    simp only [Z,normalized,cross,Function.comp_apply,map_div₀,map_mul,map_sub]
  have outputs : Outputs t u Z := by
    refine ⟨fun j => (σ j).injective.comp hz,move ht' hl,move hu' hr,fun i j he => ?_⟩
    apply e.injective
    apply adjoin_algHom_ext F
    rintro a ⟨l,hl'⟩
    let b : Y := ⟨a,subset_adjoin F _ ⟨l,hl'⟩⟩
    exact (norm i l b hl'.symm).trans ((congrFun he.normalized_eq.symm l).trans
      (norm j l b hl'.symm).symm)
  refine ⟨inferInstance,?_⟩
  rw [← AlgHom.card F Y M]
  exact outputs.three ht hu hs

end Septic.Descent
