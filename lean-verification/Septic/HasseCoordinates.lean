import Septic.HasseInterpolation
import Septic.HasseCover

/-! Записка 55. §4. Коэффициенты в поле базы и точная формула восстановления по сопряжённым элементам. -/
namespace Septic.HasseWitt
open Finset Equiv IntermediateField Module
open scoped Classical IntermediateField
variable {M A : Type} [Field M] [Field A] [Algebra A M]
    {z : Label → M} (σ : Perm Label ≃* (M ≃ₐ[A] M))
    (hσ : ∀ g i, σ g (z i) = z (g i))

namespace Interpolation

noncomputable def coord (z : Label → M) (x : M) (u : Index) :=
  ∑ g, σ g (x * dual z u)

theorem coord_mem [IsGalois A M] [FiniteDimensional A M] (z : Label → M) (x : M) (u : Index) :
    coord σ z x u ∈ Set.range (algebraMap A M) := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro τ
  obtain ⟨p,rfl⟩ := σ.surjective τ
  rw [coord,map_sum]
  exact (sum_congr rfl fun g _ => show σ p (σ g _) = σ (p*g) _ by rw [map_mul σ];rfl).trans
    (Equiv.sum_comp (Equiv.mulLeft p) (fun g => σ g (x * dual z u)))

include hσ

theorem coord_summand (g : Perm Label) (x : M) (u : Index) :
    σ g (x * dual z u) = σ g x * dual (z ∘ g) u := by
  rw [map_mul]
  have he : (σ g).toRingEquiv.toRingHom ∘ z = z ∘ g := funext (hσ g)
  exact congrArg (σ g x * ·) ((map_dual (σ g).toRingEquiv.toRingHom z u).trans (by rw [he]))

theorem reconstruct (x : M) :
    ∑ u, coord σ z x u * mon z u = x * delta z := by
  simp only [coord,sum_mul,coord_summand σ hσ,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,← expansion]
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  · rw [map_one,show z ∘ (1 : Perm Label) = z from rfl,cross_self]
    rfl
  intro g _ hg
  rw [cross_other hg,mul_zero]

end Interpolation

end Septic.HasseWitt
