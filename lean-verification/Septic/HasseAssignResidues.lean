import Septic.HasseChangeBasis
import Septic.HasseQuadraticPlace
import Septic.HasseGaussPlace

/-! Записка 55. §7. Назначение произвольных целых вычетов конечному независимому семейству с сохранением знака квадратного корня. -/
namespace Septic.HasseWitt
open IntermediateField
open scoped IntermediateField
variable {K E ι : Type} [Field K] [CharZero K] [Field E] [Algebra E K]
    [Finite ι] {y : ι → K}

theorem independent_offsets (hi : AlgebraicIndependent E y) (m : ι → ℤ) :
    AlgebraicIndependent E (fun i => (y i - m i)/17) := by
  let z (i) := (y i - m i)/17
  let A := adjoin E (Set.range z)
  apply independent_generators hi
  intro i
  have hm : z i ∈ A := subset_adjoin E _ (Set.mem_range_self i)
  have he : z i * 17 + m i = y i := by
    rw [show z i = _ from rfl,div_mul_cancel₀ _ (by norm_num : (17:K) ≠ 0),sub_add_cancel]
  rw [← he]
  exact add_mem (mul_mem hm (ofNat_mem A 17)) (intCast_mem A _)

theorem assign_residues {r : K} (hr : r^2 = 21) (hi : AlgebraicIndependent ℚ y)
    (m : ι → ℤ) :
    ∃ W : ValuationSubring K, CharP (Resid W) 17 ∧ Reduces W r 2 ∧
      Reduces W ((3+2*r)/9) 14 ∧ ∀ i, Reduces W (y i) (m i) := by
  let E := algebraicClosure ℚ K
  have ha : IsAlgebraic ℚ r := IsAlgebraic.of_pow (n:=2) (by decide)
    (by rw [hr,← map_ofNat (algebraMap ℚ K) 21];exact isAlgebraic_algebraMap _)
  let s : E := ⟨r,mem_algebraicClosure_iff.mpr ha⟩
  have hs : s^2 = 21 := by
    apply E.val.injective
    rw [map_pow,map_ofNat]
    exact hr
  obtain ⟨U,h17,h2,hl,h0⟩ := quadratic_place hs
  letI := h17
  obtain ⟨W,j,z,hj,hy,_⟩ := gauss_place U (independent_offsets (hi.extendScalars E) m)
  letI := j.toAlgebra
  have h2' := hj.map h2
  have hl' := hj.map hl
  have h0' := hj.map h0
  rw [map_ofNat] at h2'
  rw [map_div₀,map_add,map_mul,map_ofNat,map_ofNat,map_ofNat,map_ofNat] at hl'
  rw [map_ofNat,map_zero] at h0'
  refine ⟨W,charP_of_injective_algebraMap' (Resid U) (Resid W) 17,h2',hl',?_⟩
  intro i
  have hm : Reduces W (m i) (m i) :=
    ⟨m i,map_intCast W.subtype _,map_intCast (IsLocalRing.residue W) _⟩
  have hh := ((hy i).mul h0').add hm
  rwa [div_mul_cancel₀ _ (by norm_num : (17:K) ≠ 0),sub_add_cancel,mul_zero,zero_add] at hh

end Septic.HasseWitt
