import Septic.MotionsFullGeneric

/-! Записка 61. §6. Доминантность на малой модели по семейству над исходными константами. -/
namespace Septic.Motions
open IntermediateField Polynomial
open scoped Classical IntermediateField
variable {F k L M E : Type} [Field F] [Field k] [Field L] [Field M] [Field E]
    [Algebra F M] [Algebra F E] [Algebra F L] [Algebra L M] [Algebra L E]
    [IsScalarTower F L M] [IsScalarTower F L E] [Algebra F k] [Algebra k E]
    [IsScalarTower F k E] {n d m : ℕ} {x : Fin n → L} {z : Fin d → M} {f : E[X]}

theorem power_change {N : Type} [Field N] [Algebra L N] [Algebra E N]
    [IsScalarTower L E N] (x : Fin n → L) (v : Fin (d+1) → N) :
    combination (powerPlane d (algebraMap L E ∘ x)) v =
      combination (powerPlane d x) v := by
  funext l
  simp only [combination,powerPlane,Function.comp_apply,Algebra.smul_def,map_pow,
    ← IsScalarTower.algebraMap_apply L E N]

set_option maxHeartbeats 900000 in
theorem Family.full_model [CharZero E] (h : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (algebraMap L E (x i)) f = 0)
    (hl : d+1 < n) (hr : n-1-(d+1) ≤ m) (hz : AlgebraicIndependent L z) :
    FullImage F (combination (powerPlane d x) (Fin.cons 1 z)) := by
  let A := MvPolynomial (Fin d) E
  let N := FractionRing A
  letI : Algebra L N := ((algebraMap E N).comp (algebraMap L E)).toAlgebra
  letI : Algebra F N := ((algebraMap E N).comp (algebraMap F E)).toAlgebra
  letI : Algebra k N := ((algebraMap E N).comp (algebraMap k E)).toAlgebra
  letI := IsScalarTower.of_algebraMap_eq (R:=L) (S:=E) (A:=N) fun _ => rfl
  letI := IsScalarTower.of_algebraMap_eq (R:=F) (S:=E) (A:=N) fun _ => rfl
  letI := IsScalarTower.of_algebraMap_eq (R:=k) (S:=E) (A:=N) fun _ => rfl
  letI := IsScalarTower.of_algebraMap_eq (R:=F) (S:=k) (A:=N) fun a => by
    rw [IsScalarTower.algebraMap_apply F E N,IsScalarTower.algebraMap_apply F k E];rfl
  letI := IsScalarTower.of_algebraMap_eq (R:=F) (S:=L) (A:=N) fun a => by
    rw [IsScalarTower.algebraMap_apply F E N,IsScalarTower.algebraMap_apply F L E];rfl
  let w (i : Fin d) := algebraMap A N (MvPolynomial.X i)
  have hw : AlgebraicIndependent E w := (MvPolynomial.algebraicIndependent_X (Fin d) E).map'
    (f:=IsScalarTower.toAlgHom E A N) (IsFractionRing.injective _ _)
  apply full_generic hz (hw.restrictScalars (algebraMap L E).injective)
  rw [← power_change (E:=E)]
  exact FullImage.restrict (k:=k) fun _ _ hb =>
    h.power_dimension ((algebraMap L E).injective.comp hi) hx hl hr hw hb

end Septic.Motions
