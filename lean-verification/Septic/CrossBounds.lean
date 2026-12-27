import Septic.CriticalIndependence
import Septic.SepticTheta

/-! Записка 44, §9. У семи точек четыре свободных двойных отношения.
Общий квадратичный образ исходной конфигурации сохраняет не менее
трёх независимых координат. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F k Ω : Type} [Field F] [Field k] [Field Ω] [Algebra F Ω] [Algebra k Ω]
    {x : Label → Ω} {p q : Ω}

theorem cross_rank_four (F : Type) [Field F] [Algebra F Ω] (hi : Function.Injective x) :
    crossRank F x ≤ 4 := by
  let z : Fin 4 → Ω := ![normalized x 3,normalized x 4,normalized x 5,normalized x 6]
  let L := adjoin F (Set.range z)
  have he (i : Fin 4) : z i ∈ L := subset_adjoin F _ (Set.mem_range_self i)
  have hl : crossField F x ≤ L := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · simp [normalized,cross]
    · have h₁ := sub_ne_zero.mpr (hi.ne (by decide : (1:Label) ≠ 0))
      have h₂ := sub_ne_zero.mpr (hi.ne (by decide : (1:Label) ≠ 2))
      change normalized x 1 ∈ L
      rw [normalized,cross,mul_comm (x 1-x 0),div_self (mul_ne_zero h₂ h₁)]
      exact L.one_mem
    · simp [normalized,cross]
    · exact he 0
    · exact he 1
    · exact he 2
    · exact he 3
  apply (trdeg_le_of_injective (inclusion hl) (inclusion hl).injective).trans
  simpa using trdeg_generators F z

theorem critical_triple [CharZero k] [CharZero Ω] [IsAlgClosed Ω] [Algebra F k]
    [IsScalarTower F k Ω] {a b c : Ω} (hi : AlgebraicIndependent k ![a,b,c])
    (hx : RootLabels a b c x) (ht : Algebra.trdeg k Ω = 3)
    {A : IntermediateField F Ω} (hm : ∀ i, x i ∈ A)
    (hp : Transcendental A p) (hq : Transcendental A⟮p⟯ q) :
    AlgebraicIndependent F (normalized (criticalImage p q x) ∘ crossSlots) := by
  apply critical_independence hm hp hq
  have he := (wedge_ne_iff_independent k _).mp (septic_theta_ne hi hx ht)
  exact he.restrictScalars (algebraMap F k).injective

end Septic
