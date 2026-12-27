import Septic.PencilParameters
import Septic.FreeParameter
import Septic.RelativePlanes

/-! Записка 47, §8. Из двух независимых координат карты пучков
получаем независимую пару конечных критических точек. -/
namespace Septic.Diagram
open IntermediateField
open scoped IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M] {p q : M} {s : Fin 2 → M}

theorem independent_generators (hi : AlgebraicIndependent F s)
    (hs : ∀ i, s i ∈ F⟮p⟯⟮q⟯) : Transcendental F p ∧ Transcendental F⟮p⟯ q := by
  let L := F⟮p⟯⟮q⟯
  let t (i) : L := ⟨s i,hs i⟩
  letI : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hh : AlgebraicIndependent F t := AlgebraicIndependent.of_comp
    (IsScalarTower.toAlgHom F L M) hi
  have hd : 2 ≤ Algebra.trdeg F L := by simpa using hh.cardinalMk_le_trdeg
  letI : FaithfulSMul F F⟮p⟯ :=
    (faithfulSMul_iff_algebraMap_injective F F⟮p⟯).mpr (algebraMap F F⟮p⟯).injective
  letI : FaithfulSMul F⟮p⟯ L :=
    (faithfulSMul_iff_algebraMap_injective F⟮p⟯ L).mpr (algebraMap F⟮p⟯ L).injective
  letI : IsScalarTower F F⟮p⟯ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [← trdeg_add_eq F F⟮p⟯] at hd
  constructor
  · intro hp
    rw [rank_simple_zero hp,zero_add] at hd
    have hu := hd.trans (rank_simple (F := F⟮p⟯) q)
    norm_num at hu
  · intro hq
    unfold L at hd
    rw [rank_simple_zero hq,add_zero] at hd
    have hu := hd.trans (rank_simple (F := F) p)
    norm_num at hu

structure CriticalPairData (s : Fin 2 → M) (p q : M) : Prop where
  left : p ≠ 0
  right : q ≠ 0
  product : s 0 = (p*q)⁻¹
  sum : s 1 = (p⁻¹+q⁻¹)/2

theorem independent_critical [CharZero M] [IsAlgClosed M] (hi : AlgebraicIndependent F s) :
    ∃ p q, CriticalPairData s p q ∧ Transcendental F p ∧ Transcendental F⟮p⟯ q := by
  obtain ⟨l,hl⟩ := IsAlgClosed.exists_pow_nat_eq (s 1 ^ 2 - s 0) (n := 2) (by decide)
  let p := (s 1 + l)⁻¹
  let q := (s 1 - l)⁻¹
  have he : s 0 = (s 1 + l) * (s 1 - l) := by linear_combination hl
  have hn : (s 1 + l) * (s 1 - l) ≠ 0 := he ▸ hi.ne_zero 0
  have h : CriticalPairData s p q := by
    refine ⟨inv_ne_zero (left_ne_zero_of_mul hn),inv_ne_zero (right_ne_zero_of_mul hn),?_,?_⟩
    · unfold p q
      rw [← mul_inv,inv_inv]
      exact he
    · simp only [p,q,inv_inv]
      ring
  refine ⟨p,q,h,independent_generators hi ?_⟩
  let L := F⟮p⟯⟮q⟯
  have hp : p ∈ L := L.algebraMap_mem (⟨p,mem_adjoin_simple_self F p⟩ : F⟮p⟯)
  have hq : q ∈ L := mem_adjoin_simple_self F⟮p⟯ q
  intro i
  fin_cases i
  · exact h.product.symm ▸ L.inv_mem (L.mul_mem hp hq)
  · exact h.sum.symm ▸ L.div_mem (L.add_mem (L.inv_mem hp) (L.inv_mem hq)) (by simp)

end Septic.Diagram
