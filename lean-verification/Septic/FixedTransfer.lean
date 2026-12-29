import Septic.FixedArrow
import Septic.FrameTransfer

/-! Записка 51. Локальная оценка для фиксированной стрелки с квадратом. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}
open IntermediateField
variable {k : Type} [Field k] [Algebra k M] {D : IntermediateField k M}
    {u : Label → M}

structure SquareData (D : IntermediateField k M) (x y t : Label → M) where
  B : Arrow D x y
  C : Arrow D (fun i => (y i)^2) (fun i => (t i)^2)
  distinct : Function.Injective (fun i => (t i)^2)

namespace SquareData
variable (H : SquareData D x y t)
include H

theorem inj : Function.Injective t := fun _ _ he => H.distinct (congrArg (fun z => z^2) he)

theorem link (hv : ∀ a ∈ D, a ∈ v.valuationSubring) : SquareLink v x y t := by
  have hh := H.C.pair.symm.injective H.distinct
  have hy : Function.Injective y := fun _ _ he => hh (congrArg (fun z => z^2) he)
  have hx := H.B.pair.symm.injective hy
  refine ⟨fun _ _ h => H.B.distance hv hx h,fun _ _ h => hh.ne h,?_,
    fun i hi => (H.B.large hv hi).1,fun i hi _ => (H.B.large hv hi).2⟩
  intro i j he
  exact (square_le v (a:=t i) (b:=t j) (H.distinct.ne he)).trans (H.C.distance hv hh he).le

theorem bound [CharZero k] [CharZero M]
    (hv : ∀ a ∈ D, a ∈ v.valuationSubring)
    (ht : ∀ a ∈ crossField k t, a ∈ v.valuationSubring)
    (hx : Hamilton x) (hp : ∏ i, x i = -1) :
    total (contact v t) ≤ 11 * mass v x := by
  obtain ⟨φ,_⟩ := residue_embedding hv
  letI : CharZero (Resid v.valuationSubring) := residue_charZero (φ.comp (algebraMap k D))
  have h2 := constant_unit hv (show (2:M) ∈ D by simp)
    (by norm_num)
  exact local_bound hx hp (contacts H.inj ht) ((H.link hv).transfer (ultra hv) h2)

end SquareData

end Septic.Parameters
