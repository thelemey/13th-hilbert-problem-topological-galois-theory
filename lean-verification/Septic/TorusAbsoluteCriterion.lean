import Septic.TorusAbsoluteWitness

/-! Записка 57. §5. Эквивалентность неразрешимости общей септики и существования поля уровня d с нетривиальным H¹. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {x : Label → Ω} {K : IntermediateField k Ω} {d : ℕ}

theorem HasAbsoluteClass.obstruct [CharZero k] {G : Type} [Group G]
    (h : HasAbsoluteClass k G d) {n : ℕ} (f : G →* Equiv.Perm (Fin n)) (hf : Function.Injective f)
    {z : Fin n → Ω} (hi : AlgebraicIndependent k z) :
    ¬ SplitsAt (unorderedField k z) z d := by
  obtain ⟨M,_,_,Q,ha,hc,hn⟩ := h
  letI : CharZero M := (RingHom.charZero_iff (algebraMap k M).injective).mp inferInstance
  letI : IsAlgClosed M := ha.isAlgClosed
  exact (hOne_finite.mp hn).obstruct f hf hc hi

theorem absolute_criterion [CharZero Ω] [IsAlgClosed Ω] (hi : AlgebraicIndependent k x)
    (hd : 1 ≤ d) :
    ¬ SplitsAt (unorderedField k x) x d ↔ HasAbsoluteClass k A7 d := by
  letI : CharZero k := RingHom.charZero (algebraMap k Ω)
  exact ⟨absolute_witness hi.injective hd,fun h => h.obstruct A7.subtype Subtype.val_injective hi⟩

theorem two_criterion [CharZero Ω] [IsAlgClosed Ω] (hi : AlgebraicIndependent k x) :
    ¬ SplitsAt ((orientation 7).base k x) x 2 ↔ HasAbsoluteClass k A7 2 := by
  rw [orientation_iff hi.injective (by decide : 1 ≤ 2)]
  exact absolute_criterion hi (by decide)

end Septic.Torus
