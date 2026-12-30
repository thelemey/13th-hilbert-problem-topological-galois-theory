import Septic.MotionsPowerImage
import Septic.MotionsFiniteRatios

/-! Записка 61. §6. Достаточное условие на аффинный класс без требования о базисе поля определения. -/
namespace Septic.Motions
open Finset Polynomial IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L]
    [Algebra L M] [Algebra k M] [IsScalarTower k L M] {d n e m : ℕ}
    {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))} {f : L[X]}
    {T : Finset (MvPolynomial (Fin n) k)} {B : Finset (MvPolynomial T k)}
    {U : Fin (d+1) → Fin n → L} {A : Fin d × T → M}
    {x : Fin n → L} {z : Fin d → M} {l b : Fin n} {p : T}
variable {K : Type} [Field K] [Algebra k K] [Algebra K M] [IsScalarTower k K M]

def FullImage (k : Type) [Field k] [Algebra k M] (y : Fin n → M) : Prop :=
  ∀ l b, y b ≠ y l → affRank k y l b = n-2

theorem QuotientModel.full_image [Infinite k] [CharZero M] [IsAlgClosed M]
    (h : QuotientModel G i e T B) (hi : Function.Injective x) (hl : d+1 < n)
    (hy : FullImage K (combination (powerPlane d x) (Fin.cons 1 z)))
    (hp : MvPolynomial.aeval z (chartForms (planeForms (powerPlane d x) T) 1 p) ≠ 0) :
    (↑(n-2) : Cardinal) ≤ imageDimension K (fun q => MvPolynomial.aeval z
      (chartForms (planeForms (powerPlane d x) T) 1 q)) p := by
  let y := combination (powerPlane d x) (Fin.cons 1 z)
  have hn : (Fin.cons 1 z : Fin (d+1) → M) ≠ 0 := by
    intro he
    simpa using congrFun he 0
  obtain ⟨l,b,hb⟩ := (powerPlane_independent hi hl).varies hn
  simp only [chartForms_eval,map_one,planeForms_eval] at hp ⊢
  rw [← hy l b hb]
  exact h.image_lower (K:=K) hb hp

end Septic.Motions
