import Septic.SquareLogRank

/-! Записка 48, §6. Спуск без условия на размерность U.
Любой выбор ранга один или два даёт согласованный выбор над
полем корня с квадратом z/N(z). -/
namespace Septic
open Module IntermediateField
open scoped IntermediateField
variable {k E M Ω : Type} [Field k] [Field E] [Field M] [Field Ω]
    [Algebra k E] [Algebra k M] [Algebra E M] [IsScalarTower k E M]
    [IsGalois E M] [CharZero E] [CharZero M]
    [Algebra M Ω] [Algebra E Ω] [Algebra k Ω]
    [IsScalarTower E M Ω] [IsScalarTower k M Ω] [IsAlgClosure M Ω] [IsAlgClosed Ω] [CharZero Ω]
    {x : Label → M} (π : A7 ≃* (M ≃ₐ[E] M)) (hx : PermutesSeven π x)
    (hi : Function.Injective x) (σ : Label ↪ (E⟮x 0⟯ →ₐ[E] M))
    (hσ : slots σ (rootAt E (x 0)) = x)

noncomputable def normRatio {A : Type} [Field A]
    (E : Type) [Field E] [Algebra E A] (z : A) := z / algebraMap E A (Algebra.norm E z)

include hx hi hσ in
theorem norm_choice {z : E⟮x 0⟯} {v : Label → Ω}
    (hv : ∀ i, v i^2 = algebraMap M Ω (slots σ z i))
    (hh : HighSquare k v) (hr : crossRank k v ≠ 3) :
    ∃ h : E⟮x 0⟯, h^2 = normRatio E z := by
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  letI : IsGalois M Ω := ⟨⟩
  have hm : SquareMotion k v := relabel_square
    (fun g => ⟨(π g).restrictScalars k,slots_permute π hx σ hσ z g⟩) hv
  obtain ⟨a,ha⟩ := common_sign_descent hm hv hh.dimension hh.nonzero hh.distinct (hh.drop hr) 0
  have hd := degree_seven π hx hi 0
  have hp : (∏ i, v i)^2 = algebraMap E Ω (Algebra.norm E z) := by
    rw [← Finset.prod_pow,slot_norm (extendSlots (IsScalarTower.toAlgHom E M Ω) σ) hd]
    exact Finset.prod_congr rfl (fun i _ => hv i)
  apply slot_square_descent π hx hi σ hσ _ (v := a)
  apply (algebraMap M Ω).injective
  rw [map_pow,ha,div_pow,hv,hp]
  rw [normRatio,slots,slots,map_div₀,AlgHom.commutes,map_div₀,← IsScalarTower.algebraMap_apply]

end Septic
