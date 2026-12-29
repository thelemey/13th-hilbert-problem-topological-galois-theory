import Septic.PairFiber
import Septic.DifferentialCriterion

/-! Записка 49, §7. Любые два различных сдвига p+iq
сохраняют независимость и задают то же самое поле пары. -/
namespace Septic.ConstantCurve
open IntermediateField
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]
    {p q : M} {D : IntermediateField k M}

def shifted (p q : M) (i : ℕ) := p+i*q

theorem shift_independent (hi : AlgebraicIndependent k ![p,q]) {i j : ℕ} (hij : i ≠ j) :
    AlgebraicIndependent k ![shifted p q i,shifted p q j] := by
  obtain ⟨d,hd⟩ := coordinates_of_independent hi
  have ha (n : ℕ) : d 0 (shifted p q n) = 1 ∧ d 1 (shifted p q n) = n := by
    have hc (l) : d l n = 0 := by
      simpa only [map_natCast] using (d l).map_algebraMap (n:k)
    have h₀ : d 0 p = 1 := (hd 0 0).trans (if_pos rfl)
    have h₁ : d 1 p = 0 := (hd 0 1).trans (if_neg (by decide))
    have h₂ : d 0 q = 0 := (hd 1 0).trans (if_neg (by decide))
    have h₃ : d 1 q = 1 := (hd 1 1).trans (if_pos rfl)
    simp [shifted,Derivation.leibniz,smul_eq_mul,h₀,h₁,h₂,h₃,hc]
  have hn : (i:M)-j ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hij)
  have hn' : (j:M)-i ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hij.symm)
  apply independent_of_coordinates
  refine ⟨![(↑i-(j:M))⁻¹ • (d 1 - (j:M) • d 0),
    (↑j-(i:M))⁻¹ • (d 1 - (i:M) • d 0)],?_⟩
  intro l m
  fin_cases l <;> fin_cases m <;>
    simp [Derivation.smul_apply,Derivation.sub_apply,smul_eq_mul,(ha i).1,(ha i).2,
      (ha j).1,(ha j).2,hn,hn']

theorem shift_pair_field (k : Type) [Field k] [Algebra k M] (p q : M)
    {i j : ℕ} (hij : i ≠ j) :
    k⟮shifted p q i,shifted p q j⟯ = k⟮p,q⟯ := by
  let A := k⟮p,q⟯
  let B := k⟮shifted p q i,shifted p q j⟯
  have hp : p ∈ A := subset_adjoin k _ (by simp)
  have hq : q ∈ A := subset_adjoin k _ (by simp)
  have h (n : ℕ) : shifted p q n ∈ A := A.add_mem hp (A.mul_mem (A.natCast_mem _) hq)
  have ha : shifted p q i ∈ B := subset_adjoin k _ (by simp)
  have hb : shifted p q j ∈ B := subset_adjoin k _ (by simp)
  have hq' : q ∈ B := by
    have hn : (i:M)-j ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hij)
    rw [show q = (shifted p q i-shifted p q j)/((i:M)-j) from
      (eq_div_iff hn).mpr (by unfold shifted; ring)]
    exact B.div_mem (B.sub_mem ha hb) (B.sub_mem (B.natCast_mem _) (B.natCast_mem _))
  have hp' : p ∈ B := by
    have hh := B.sub_mem ha (B.mul_mem (B.natCast_mem i) hq')
    simpa [shifted] using hh
  apply le_antisymm <;> apply adjoin_le_iff.mpr <;> intro z hz
  · rcases (show z = shifted p q i ∨ z = shifted p q j from hz) with rfl|rfl <;> exact h _
  · rcases (show z = p ∨ z = q from hz) with rfl|rfl
    · exact hp'
    · exact hq'

theorem shifted_base (k : Type) [Field k] [Algebra k M] (p q : M)
    {i j : ℕ} (hij : i ≠ j) :
    pairBase k (shifted p q i) (shifted p q j) = pairBase k p q := by
  let B (A : IntermediateField k M) := (algebraicClosure A M).restrictScalars k
  exact congrArg B (shift_pair_field k p q hij)

end Septic.ConstantCurve
