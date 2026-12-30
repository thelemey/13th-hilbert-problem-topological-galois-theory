import Septic.CostFixedValues

/-! Записка 60. §3. Независимые значения в любой подгруппе ограничены степенью трансцендентности. -/
namespace Septic.Cost
open Finset Torus Module
open scoped Classical
variable {k D : Type} [Field k] [Field D] [Algebra k D] {V : ValuationSubring D}
    {H : Subgroup V.ValueGroupˣ} {n : ℕ}

theorem independent_values_bound (hc : ConstantUnits k V) (z : Fin n → H)
    (hi : LinearIndependent ℤ (fun i => Additive.ofMul (z i))) :
    (n : Cardinal) ≤ Algebra.trdeg k D := by
  choose x hx using fun i => unitValue_surj V (z i).val
  have hp (a : Fin n →₀ ℕ) :
      powerValue V (fun i => (x i).val) a = ((∏ i, z i ^ a i : H).val).val := by
    change V.valuation (∏ i, (x i).val ^ a i) =
      (Units.coeHom V.ValueGroup) (H.subtype (∏ i, z i ^ a i))
    simp only [map_prod,map_pow]
    exact Finset.prod_congr rfl fun i _ => congrArg (· ^ a i) (congrArg Units.val (hx i))
  have ha : AlgebraicIndependent k (fun i => (x i).val) := by
    apply independent_of_values hc (fun i => (x i).ne_zero)
    intro a b hab
    rw [hp,hp] at hab
    have hh : (∏ i, z i ^ a i) = ∏ i, z i ^ b i := Subtype.ext (Units.ext hab)
    have he := congrArg Additive.ofMul hh
    simp only [ofMul_prod,ofMul_pow] at he
    ext i
    exact Int.ofNat_injective (Fintype.linearIndependent_iffₛ.mp hi
      (fun j => (a j : ℤ)) (fun j => (b j : ℤ)) (by simpa only [natCast_zsmul] using he) i)
  simpa only [Cardinal.mk_fin] using ha.cardinalMk_le_trdeg

end Septic.Cost
