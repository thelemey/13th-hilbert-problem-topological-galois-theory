import Septic.BadRestriction
import Septic.LineField
import Septic.DiagonalJump

/-! Записка 42, §5. Сохранение индекса при спуске на любое
промежуточное поле, содержащее отношения производных. -/
namespace Septic
open Module IntermediateField

variable {k E F P : Type} [Field k] [Field E] [Field F] [Field P]
    [Algebra k E] [Algebra k F] [Algebra k P] [Algebra E F] [Algebra E P] [Algebra F P]
    [IsScalarTower k E F] [IsScalarTower k F P] [IsScalarTower E F P]
    [CharZero E] [CharZero F] [IsGalois F P] [FiniteDimensional E F] [FiniteDimensional F P]
    {η : Derivation k F F} {B : IntermediateField F P}

def LineDescended (J U : Type) [Field J] [Field U] [Algebra k J] [Algebra J F]
    [Algebra J U] (η : Derivation k F F) : Prop :=
  ∃ (_ : CharZero J) (_ : Algebra k U) (_ : IsScalarTower k J U)
    (_ : IsGalois J U) (_ : FiniteDimensional J U)
    (δ : Derivation k J J) (c : F), c ≠ 0 ∧ ExtendsDerivation δ (c • η) ∧
      ∃ A : IntermediateField J U, finrank J A = 7 ∧ BadAt δ A

set_option synthInstance.maxHeartbeats 65000
set_option maxHeartbeats 600000

theorem line_index (J : IntermediateField E F) (U : IntermediateField J P)
    [IsGalois J U] [FiniteDimensional J U]
    (ρ : A7 ≃* (U ≃ₐ[J] U)) (τ : A7 ≃* (P ≃ₐ[F] P))
    (hn : ¬∀ x : U, algebraMap P (AlgebraicClosure P) (x : P) ∈
      normalClosure E F (AlgebraicClosure P))
    (hs : BadAt η B) (hj : lineField E η ≤ J) :
    LineDescended J U η := by
  let Ω := AlgebraicClosure P
  letI : CharZero J := charZero_of_injective_algebraMap (algebraMap E J).injective
  letI : IsScalarTower k J P := IsScalarTower.of_algebraMap_eq fun a =>
    IsScalarTower.algebraMap_apply k F P a
  letI := FiniteDimensional.trans J F P
  letI : IsAlgClosure J Ω := ⟨inferInstance,Algebra.IsAlgebraic.trans J P Ω⟩
  letI : IsGalois J Ω := ⟨⟩
  obtain ⟨δ,c,hc,hf⟩ := (lineField_minimal hs.1 J).mp hj
  obtain ⟨A,ha⟩ := exists_degree_seven ρ
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,δ,c,hc,hf,A,ha,
    badAt_restrict (Ω := Ω) ρ τ hf ha ?_ (badAt_scale τ hs hc)⟩
  intro h
  apply hn
  intro x
  exact smaller_closure (E := E) (J := J) (F := F) (Ω := Ω) (h x)

end Septic
