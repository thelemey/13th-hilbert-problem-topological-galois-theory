import Septic.GeometricParity
import Septic.SepticSigns

/-! Записка 46. Раздельность и чётность семи пар слоёв,
род не меньше 16, а в негамильтоновом случае не меньше 33. -/
namespace Septic
open IntermediateField

variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k E] [Algebra E M]
    [Algebra k M] [IsScalarTower k E M] [CharZero E] [CharZero k] [IsAlgClosed k]
    [CharZero M]

theorem septic_parity [IsGalois E M] (ρ : A7 ≃* (M ≃ₐ[E] M))
    {y : Label → M} (hy : PermutesSeven ρ y) (hi : Function.Injective y)
    (hf : (⊤ : IntermediateField k E).FG) (ht : Algebra.trdeg k E = 3)
    (hr : crossRank k y = 3) (hz : crossRank k (fun i => y i ^ 2) = 2)
    (hh : HasHamilton y) :
    FiberParityBounds k (fiberEmbedding (signsMap k M) y ∘ y) := by
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  have hm : Algebra.trdeg k M = 3 := by
    rw [← trdeg_add_eq k E,trdeg_eq_zero (R := E),add_zero,ht]
  have hu : Algebra.trdeg k (AlgebraicClosure M) = 3 := by
    rw [← trdeg_add_eq k M,trdeg_eq_zero (R := M),add_zero,hm]
  exact geometric_parity (signsMap k M) (fun g => ⟨(ρ g).restrictScalars k,hy g⟩) hi
    (fg_finite_extension hf) hm hu hr hz hh

end Septic
