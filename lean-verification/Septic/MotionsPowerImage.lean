import Septic.MotionsPowerDimension
import Septic.MotionsQuotientField
import Septic.MotionsQuotientCuts
import Septic.MotionsCutBertini

/-! Записка 61. §6. Размерность образа общей монической подстановки в проективном факторе. -/
namespace Septic.Motions
open Finset Polynomial IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L]
    [Algebra L M] [Algebra k M] [IsScalarTower k L M] {d n e m : ℕ}
    {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))} {f : L[X]}
    {T : Finset (MvPolynomial (Fin n) k)} {B : Finset (MvPolynomial T k)}
    {U : Fin (d+1) → Fin n → L} {A : Fin d × T → M}
    {x : Fin n → L} {z : Fin d → M} {l b : Fin n} {p : T}

theorem QuotientModel.power_image [Infinite k] [CharZero M] [IsAlgClosed M]
    (h : QuotientModel G i e T B) (hf : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hl : d+1 < n) (hr : n-1-(d+1) ≤ m) (hz : AlgebraicIndependent L z)
    (hp : MvPolynomial.aeval z (chartForms (planeForms (powerPlane d x) T) 1 p) ≠ 0) :
    imageDimension k (fun q => MvPolynomial.aeval z
      (chartForms (planeForms (powerPlane d x) T) 1 q)) p = (↑(n-2) : Cardinal) := by
  let y := combination (powerPlane d x) (Fin.cons 1 z)
  have hn : (Fin.cons 1 z : Fin (d+1) → M) ≠ 0 := by
    intro he
    simpa using congrFun he 0
  obtain ⟨l,b,hb⟩ := (powerPlane_independent hi hl).varies hn
  simp only [chartForms_eval,map_one,planeForms_eval] at hp ⊢
  change Algebra.trdeg k (adjoin k (Set.range (orbitRatios y p))) = _
  rw [← cast_rank,h.rank_eq hb hp,hf.power_dimension hi hx hl hr hz hb]

end Septic.Motions
