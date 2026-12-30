import Septic.PriceSecantParameter
import Septic.PriceTensorPair

/-! Записка 58. §8. Совместное восстановление пропущенного коэффициента по двум секущим. -/
namespace Septic.Price
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k U Ω I : Type} [Field k] [Field U] [Field Ω] [Algebra k U]
    [Algebra k Ω] [Algebra U Ω] [IsScalarTower k U Ω]
    [Fintype I] {t : I → Ω} {f : I → U} {q : I} {φ : U →ₐ[k] Ω}

theorem Secant.pair [IsAlgClosed k] {ψ : U →ₐ[k] Ω} (h : Secant t f φ)
    (h' : Secant t f ψ) (ht : AlgebraicIndependent U t) (hu : Algebra.IsAlgebraic k⟮f q⟯ U)
    (hd : ∃ i, φ (f i) ≠ algebraMap U Ω (f i)) (hd' : ∃ i, ψ (f i) ≠ algebraMap U Ω (f i)) :
    ∃ (F : Type) (_ : Field F) (l r : F →+* Ω),
      (∀ a, Coupled l r (algebraMap U Ω a) (algebraMap U Ω a)) ∧
      (∀ a, Coupled l r (φ a) (ψ a)) ∧ ∀ i, Coupled l r (t i) (t i) := by
  let B := omittedField U t q
  letI : IsScalarTower k B Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨F,hF,l,r,hb,hc⟩ :=
    coupled_tensor (B:=B) φ ψ hu (h.parameter ht hu hd) (h'.parameter ht hu hd')
  have ha (a : U) : Coupled l r (algebraMap U Ω a) (algebraMap U Ω a) :=
    hb ⟨_,B.algebraMap_mem a⟩
  have he (i : I) (hi : i ≠ q) : Coupled l r (t i) (t i) :=
    hb ⟨_,mem_omitted U hi⟩
  refine ⟨F,hF,l,r,ha,hc,?_⟩
  intro i
  by_cases hi : i = q
  · subst i
    have hz : Coupled l r 0 0 := ⟨0,map_zero _,map_zero _⟩
    have hs := h.solve (h.separates ht hu hd)
    have hs' := h'.solve (h'.separates ht hu hd')
    refine (congrArg₂ (Coupled l r) hs hs').mpr ?_
    apply Coupled.div _ ((hc _).sub (ha _))
    exact hz.sub (Coupled.sum _ fun j hj =>
      (he j (mem_erase.mp hj).1).mul ((hc _).sub (ha _)))
  exact he i hi

end Septic.Price
