import Septic.WildReadyProperty
import Septic.WildTheoremOne

/-! Записка 56. §6. Условие P на каждом этапе всех башен теоремы 1 над поперечной парой. -/
namespace Septic.Wild
open HasseWitt IntermediateField IsLocalRing
open scoped IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [CharZero K] [CharZero Ω]
    [IsAlgClosed K] [IsAlgClosed Ω] {W : ValuationSubring K} [CharP (Resid W) 17]
    {a b c : Ω} {r : K} {x : Label → Ω} {U Z : Ratio3 W} {u₀ v₀ : Resid W}
    (hr : Reduces W r 2) (hi : AlgebraicIndependent K ![a,b,c]) (hx : RootLabels a b c x)
    (hu : U.Constant (IsLocalRing.residue W) u₀) (hz : Z.Constant (IsLocalRing.residue W) v₀)
    (huz : U.Nondegenerate Z (IsLocalRing.residue W) u₀ v₀)

include hr hi hx hu hz huz

theorem property_towers (ht : Algebra.trdeg K Ω = 3) :
    ∃ (V : ValuationSubring Ω) (j : Resid W →+* Resid V), ExtendsPlace W V j ∧
      ∀ D : IntermediateField K Ω, D ≤ pairClosure K (U.atPoint a b c) (Z.atPoint a b c) →
        let E := orientedBase K a b c x ⊔ D
        Property E x r ∧
        ∀ (n : ℕ) (y d : ℕ → Ω), y 0 = a → (∀ i < n, d i ∈ D ∧ d i ∈ V) →
          (∀ i < n, y (i+1)^17-y (i+1) = y i + d i) → Property (stage E y n) x r := by
  obtain ⟨s,rfl⟩ := residue_surjective (R:=W) u₀
  obtain ⟨t,rfl⟩ := residue_surjective (R:=W) v₀
  have he (i : W) : Reduces W (W.subtype i) (IsLocalRing.residue W i) := ⟨i,rfl,rfl⟩
  obtain ⟨V,j,hj,h⟩ := start_shift he (Frobenius.lambda_reduces hr) hi hx hu hz huz
  refine ⟨V,j,hj,fun D hD => ?_⟩
  intro E
  let S := {d | d ∈ D ∧ d ∈ V}
  have hh : Ready E x (algebraMap K Ω ((3+2*r)/9)) S a := h D hD
  refine ⟨hh.property hi hx ht le_sup_left,?_⟩
  intro n y d hy hd hv
  have hl : orientedBase K a b c x ≤ E := le_sup_left
  have ha : y 0 ∈ E := by
    rw [hy]
    exact hl (coeff_le_oriented K a b c x (subset_adjoin K _ (Set.mem_range_self (0 : Fin 3))))
  have hs : S ⊆ (E : Set Ω) := fun _ h => (show D ≤ E from le_sup_right) h.1
  rw [← hy] at hh
  exact (tower hh ha hs (d:=d) hd hv).1.property hi hx ht (hl.trans (below_stage E y n))

end Septic.Wild
