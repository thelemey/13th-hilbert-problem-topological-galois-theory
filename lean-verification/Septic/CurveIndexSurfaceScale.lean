import Septic.CostConeBase
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Записка 04. §7. Подстановка общей гомотетии в элементарные симметрические функции. -/
namespace Septic.CurveIndex
open Finset MvPolynomial Cost
open scoped Classical
variable {k : Type} [Field k] {m n r : ℕ} {I : Ideal (RootRing k n)}

noncomputable def homothety (I : Ideal (RootRing k n)) :
    RootRing k n →ₐ[k] Polynomial (RootRing k n ⧸ I) :=
  aeval (fun i => Polynomial.X * Polynomial.C (Ideal.Quotient.mk I (X i)))

theorem homothety_esymm (I : Ideal (RootRing k n)) (d : ℕ) :
    homothety I (esymm (Fin n) k d) =
      Polynomial.X^d * Polynomial.C (Ideal.Quotient.mk I (esymm (Fin n) k d)) := by
  unfold homothety esymm
  rw [map_sum,map_sum,map_sum,mul_sum]
  apply sum_congr rfl
  intro s hs
  simp only [map_prod,aeval_X,prod_mul_distrib,prod_const,(mem_powersetCard.mp hs).2]

theorem homothety_one (I : Ideal (RootRing k n)) (p : RootRing k n) :
    Polynomial.eval 1 (homothety I p) = Ideal.Quotient.mk I p := by
  let f := (Polynomial.aeval (R:=RootRing k n ⧸ I) (1 : RootRing k n ⧸ I)).restrictScalars k
  have he : f.comp (homothety I) = Ideal.Quotient.mkₐ k I := by
    ext i
    change Polynomial.eval 1 (homothety I (X i)) = Ideal.Quotient.mk I (X i)
    simp [homothety]
  exact DFunLike.congr_fun he p

theorem homothety_ker (k : Type) [Field k] (m r : ℕ) :
    RingHom.ker (homothety (coneIdeal k m r)) = coneIdeal k m r := by
  let I := coneIdeal k m r
  apply le_antisymm
  · intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← homothety_one,RingHom.mem_ker.mp hp,Polynomial.eval_zero]
  change coneIdeal k m r ≤ RingHom.ker (homothety I)
  rw [coneIdeal,Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  have hh : esymm (Fin (m+r)) k (i.val+1) ∈ I := Ideal.subset_span (Set.mem_range_self i)
  rw [SetLike.mem_coe,RingHom.mem_ker,homothety_esymm,Ideal.Quotient.eq_zero_iff_mem.mpr hh,
    map_zero,mul_zero]

end Septic.CurveIndex
