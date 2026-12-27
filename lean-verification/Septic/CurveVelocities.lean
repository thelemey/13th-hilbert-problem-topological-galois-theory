import Septic.FormsExt
import Septic.CrossRank

/-! Записка 43, §3. Все скорости точек из поля кривой являются
кратными одного и того же столбца над этим полем. -/
namespace Septic
open Module IntermediateField

variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]

theorem curve_velocities (D : IntermediateField k M) (hd : Algebra.trdeg k D = 1)
    {t : Label → M} (ht : ∀ i, t i ∈ D) :
    ∃ b : Label → M, (∀ i, b i ∈ D) ∧
      ∀ d : Derivation k M M, ∃ l : M, ∀ i, d (t i) = l*b i := by
  obtain ⟨x,hx⟩ := finite_coordinates (n := 1) (show Algebra.trdeg k D = (1 : ℕ) by simpa)
  obtain ⟨B,_⟩ := differential_basis hx
  let v (i : Label) := KaehlerDifferential.D k D (⟨t i,ht i⟩ : D)
  let c (i : Label) := B.repr (v i) 0
  refine ⟨fun i => (c i : M),fun i => (c i).property,fun d => ?_⟩
  let δ := d.compAlgebraMap D
  refine ⟨δ.liftKaehlerDifferential (B 0),fun i => ?_⟩
  have he : c i • B 0 = v i := by simpa [c] using B.sum_repr (v i)
  change δ (⟨t i,ht i⟩ : D) = _
  conv_lhs => rw [← δ.liftKaehlerDifferential_comp]
  change δ.liftKaehlerDifferential (v i) = _
  rw [← he,map_smul,Algebra.smul_def,mul_comm]
  rfl

end Septic
