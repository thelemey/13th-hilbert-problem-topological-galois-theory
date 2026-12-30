import Septic.CostMatrixClosure
import Septic.CostDirections
import Septic.TorusResidue

/-! Записка 60. §4. Независимые бесконечно малые приращения без расширения поля вычетов. -/
namespace Septic.Cost
open Finset Torus IntermediateField
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω] {n : ℕ} {x : Fin n → Ω}
    {V : ValuationSubring Ω}

theorem power_value_ne (h : Function.Injective (powerValue V x)) (i : Fin n) :
    V.valuation (x i) ≠ 1 := by
  intro he
  have ha : powerValue V x (Finsupp.single i 1) = powerValue V x 0 := by
    unfold powerValue
    rw [prod_eq_single i]
    · simp [he]
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  exact one_ne_zero (show (1:ℕ) = 0 by simpa using DFunLike.congr_fun (h ha) i)

theorem perturb [IsAlgClosed M] [IsGalois (matrixBase M x) Ω]
    (hi : AlgebraicIndependent M x) (c : Fin n → M) :
    ∃ (y : Fin n → Ω) (V : ValuationSubring Ω) (j : M ≃+* Resid V),
      AlgebraicIndependent M y ∧ ∀ i, Reduces V (y i) (j (c i)) := by
  letI : Algebra.IsAlgebraic (generated M x) Ω :=
    ⟨fun z => transport_algebraic (RingHom.id Ω)
      (fun a : matrixBase M x => algebraic_mem_of (matrixBase_le M x a.property))
      (Algebra.IsAlgebraic.isAlgebraic (R:=matrixBase M x) z)⟩
  have hn (i) : x i ≠ 0 := by
    intro hz
    exact hi.transcendental i (by rw [hz];exact isAlgebraic_zero)
  obtain ⟨V,l,hc,hv⟩ := monomial_place hi
  letI : Algebra M (Resid V) := l.toAlgebra
  let j := RingEquiv.ofBijective l ⟨l.injective,all_residues hc hn hv⟩
  let u (i) := if V.valuation (x i) < 1 then x i else (x i)⁻¹
  let y (i) := u i + algebraMap M Ω (c i)
  refine ⟨y,V,j,?_,fun i => ?_⟩
  · apply HasseWitt.independent_generators hi
    intro i
    let B := adjoin M (Set.range y)
    have hu : u i ∈ B := by
      have hh := B.sub_mem (show y i ∈ B from subset_adjoin M _ (Set.mem_range_self i))
        (B.algebraMap_mem (c i))
      simpa only [y,add_sub_cancel_right] using hh
    by_cases h : V.valuation (x i) < 1
    · simpa only [u,if_pos h] using hu
    simpa only [u,if_neg h,inv_inv] using B.inv_mem hu
  have hu : Reduces V (u i) 0 := by
    apply reduces_zero_iff.mpr
    unfold u
    split
    · assumption
    next h =>
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (lt_of_le_of_ne (le_of_not_gt h) (power_value_ne hv i).symm)
  exact zero_add (l (c i)) ▸ hu.add (hc (c i))

end Septic.Cost
