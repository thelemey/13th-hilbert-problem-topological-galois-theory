import Septic.PriceGeneral
import Septic.PriceSymmetric

/-! Записка 58. §3. Делимость каждой степени спуска симметрической группы. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {k Ω P M : Type} [Field k] [Field Ω] [Field P] [Field M]
    [Algebra k Ω] {E : IntermediateField k Ω}
variable {G : Type} [Group G] [Finite G] [Algebra k P]
    {j : P →ₐ[k] Ω} {ρ : G →* (P ≃ₐ[k] P)}
variable {n : ℕ} {x : Fin n → P} {f : GroupAt j E →* G}

theorem symmetric_divisor [IsAlgClosed k] [CharZero k] [CharZero Ω]
    {l : ℕ} {σ : Equiv.Perm (Fin l) →* (P ≃ₐ[k] P)}
    (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective σ) (hl : LinearAction σ x)
    (he : base σ j ≤ E) (hp : 0 < extensionDegree (base σ j) E)
    (hd : FullDescent σ j he 1) :
    l.factorial / (Finset.Icc 1 l).lcm id ∣ extensionDegree (base σ j) E := by
  have hh := general_divisor hi ht hu hl he hp hd
  rwa [symmetric_exponent,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin] at hh

end Septic.Price
