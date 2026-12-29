import Septic.FourWeights

/-! Записка 50. Верное действие A₇ исключает род нуль без классификации конечных подгрупп PGL₂. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
open IntermediateField Module
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v w : Valuation M ℤᵐ⁰}

theorem positive_seven [CharZero M] [IsAlgClosed F] (h : CurveField F M)
    (ρ : A7 →* (M ≃ₐ[F] M)) (hf : Function.Injective ρ) : 0 < gapGenus F M := by
  by_contra! hg
  obtain ⟨g,r,hg',hn,hr⟩ := seven_normalizer
  have hs : ρ g ^ 7 = 1 := by rw [← map_pow,hg',map_one]
  have he : ρ g ≠ 1 := fun h => hn (hf (h.trans (map_one ρ).symm))
  have hc : ρ r * ρ g = ρ g ^ 2 * ρ r := by rw [← map_mul,hr,map_mul,map_pow]
  obtain ⟨x,a,hx,ha,hu⟩ := line_eigen h (Nat.eq_zero_of_le_zero hg) hs he
  have hx' : x ≠ 0 := fun h => hx.ne 0 (h.trans (map_zero _).symm)
  exact product_dependence h hx (hx.map (ρ r)) (four_weights hs hc hx' hu ha)

theorem positive_seven_over {J : Type} [Field J] [Algebra F J] [Algebra J M]
    [IsScalarTower F J M] [CharZero M] [IsAlgClosed F] (h : CurveField F M)
    (π : A7 ≃* (M ≃ₐ[J] M)) : 0 < gapGenus F M := by
  let ρ : A7 →* (M ≃ₐ[F] M) :=
    { toFun := fun g => (π g).restrictScalars F
      map_one' := by rw [map_one];rfl
      map_mul' := by intro g r;rw [map_mul];rfl }
  apply positive_seven h ρ
  intro g r he
  apply π.injective
  exact AlgEquiv.ext (fun u => DFunLike.congr_fun he u)

end Septic.Descent
