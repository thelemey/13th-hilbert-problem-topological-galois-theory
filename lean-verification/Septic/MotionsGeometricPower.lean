import Septic.MotionsGeometricSolutions
import Septic.MotionsPowerBertini

/-! Записка 61. §6. Действие вложений на всём прообразе сечения при алгебраически замкнутых константах. -/
namespace Septic.Motions
open Finset Polynomial IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L]
    [Algebra L M] [Algebra k M] [IsScalarTower k L M] {d n e m : ℕ}
    {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))} {f : L[X]}
    {T : Finset (MvPolynomial (Fin n) k)} {B : Finset (MvPolynomial T k)}
    {U : Fin (d+1) → Fin n → L} {A : Fin d × T → M}
    {x : Fin n → L} {z : Fin d → M} {l b : Fin n} {p : T}

set_option maxHeartbeats 850000 in
theorem QuotientModel.geometric_power [Infinite k] [CharZero M] [IsAlgClosed M] [IsAlgClosed k]
    (h : QuotientModel G i e T B) (hf : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hl : d+1+1 < n) (hr : n-1-(d+1) ≤ m)
    (ha : AlgebraicIndependent L A) (hz : PlaneCut (powerPlane d x) A (Fin.cons 1 z)) :
    let S := {w : Fin d → M | PlaneCut (powerPlane d x) A (Fin.cons 1 w)}
    let E := geometricBase k L A
    let N := geometricPoint k L A z
    FiniteDimensional E N ∧ Module.finrank E N = Nat.card S ∧
      ∀ w ∈ S, ∃ r : N →ₐ[E] M, r ∘ innerPoint E z = w := by
  intro S E N
  have hd : d+1 < n := by omega
  have hu : BaseFree M (planeForms (powerPlane d x) T) :=
    h.plane_free (powerPlane_independent hi hd)
  have he : S = cutSolutions (chartForms (planeForms (powerPlane d x) T) 1) A := by
    ext w
    exact (planeCut_iff _).trans (normalized_cuts hu).symm
  obtain ⟨hc,p,hp⟩ := (normalized_cuts hu).mpr ((planeCut_iff _).mp hz)
  have hrk := h.power_image hf hi hx hd hr (hc.independent hp ha) hp
  have ht : #(Fin d) + 1 ≤ imageDimension k (fun q => MvPolynomial.aeval z
      (chartForms (planeForms (powerPlane d x) T) 1 q)) p := by
    rw [hrk,mk_fin]
    exact_mod_cast (show d+1 ≤ n-2 by omega)
  rw [he]
  obtain ⟨hfin,hdeg⟩ := hc.geometric_degree hp ha ht
  exact ⟨hfin,hdeg,fun _ hw => hc.geometric_solutions hp ha ht hw⟩

end Septic.Motions
