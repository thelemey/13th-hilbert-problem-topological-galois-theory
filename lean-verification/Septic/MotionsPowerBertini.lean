import Septic.MotionsPowerImage
import Septic.RegularTensor

/-! Записка 61. §6. Целостность общего сечения на факторе после алгебраического расширения констант. -/
namespace Septic.Motions
open Finset Polynomial IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L]
    [Algebra L M] [Algebra k M] [IsScalarTower k L M] {d n e m : ℕ}
    {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))} {f : L[X]}
    {T : Finset (MvPolynomial (Fin n) k)} {B : Finset (MvPolynomial T k)}
    {U : Fin (d+1) → Fin n → L} {A : Fin d × T → M}
    {x : Fin n → L} {z : Fin d → M} {l b : Fin n} {p : T}

theorem QuotientModel.power_domain
    [Algebra k (cutPoint L A z)] [IsScalarTower k L (cutPoint L A z)]
    [Infinite k] [CharZero M] [IsAlgClosed M] [IsAlgClosed k]
    (h : QuotientModel G i e T B) (hf : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hl : d+1+1 < n) (hr : n-1-(d+1) ≤ m)
    (ha : AlgebraicIndependent L A) (hz : PlaneCut (powerPlane d x) A (Fin.cons 1 z)) :
    MatrixIntegral k (cutMatrix L A z) := by
  have hd : d+1 < n := by omega
  obtain ⟨hc,p,hp⟩ := (normalized_cuts (h.plane_free (powerPlane_independent hi hd))).mpr
    ((planeCut_iff _).mp hz)
  have he := h.power_image hf hi hx hd hr (hc.independent hp ha) hp
  apply hc.cut_domain hp ha
  rw [he,mk_fin]
  exact_mod_cast (show d+1 ≤ n-2 by omega)

open scoped TensorProduct

theorem MatrixIntegral.geometric {R I J : Type} [Field R] [Algebra k R]
    [CharZero R] {C : I × J → R} (h : MatrixIntegral k C)
    (D : Type) [Field D] [Algebra (adjoin k (Set.range C)) D]
    [Algebra.IsAlgebraic (adjoin k (Set.range C)) D] :
    IsField (R ⊗[adjoin k (Set.range C)] D) :=
  regular_tensor_field h.closed D

end Septic.Motions
