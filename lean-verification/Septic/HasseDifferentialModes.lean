import Septic.HasseCanonicalDivisor
import Septic.HasseDifferentialCount

/-! Записка 55. §4. Регулярность всех мономиальных форм. В конечных слоях исчезают полюса от Δ, а на бесконечности достаточно веса не выше 19. -/
namespace Septic.HasseWitt
open Finset Equiv IntermediateField Module Pic Frobenius
open scoped Classical IntermediateField WithZero
variable {M k : Type} [Field M] [Field k] [Algebra k M] [CharP k 17] [IsAlgClosed k]
    {z : Label → M} {t : M} (m : Cover k t z)
open KaehlerDifferential
open scoped KaehlerDifferential
variable [CharP M 17] {w : Place k M}
open Ninety

namespace Interpolation

noncomputable def term (t : M) (z : Label → M) (q : Mode) : M :=
  t ^ (q.2.val - 1) * mon z q.1

noncomputable def differential (k : Type) [Field k] [Algebra k M] (t : M) (z : Label → M)
    (q : Mode) : Ω[M⁄k] :=
  (term t z q / delta z) • D k M t

include m

omit [CharP M 17] in
theorem term_bound (q : Mode) (w : Place k M) :
    (if 1 < w.val t then (-19:ℤ) else 0) ≤ placeOrder w.val (term t z q) := by
  split
  · rename_i hv
    by_cases hz : term t z q = 0
    · simp [hz,placeOrder]
    have ht : t ≠ 0 := by rintro rfl;simp at hv
    have hu := mon_bound (roots_bound m hv) q.1
    have hs := mem_Ico.mp q.2.property
    have hw : q.2.val - 1 + weight q.1 ≤ 19 := by omega
    have h : w.val (term t z q) ≤ w.val (t^19) := by
      rw [term,map_mul,map_pow,map_pow]
      exact (mul_le_mul' le_rfl hu).trans (by rw [← pow_add];exact pow_le_pow_right₀ hv.le hw)
    have he := compare_order hz (pow_ne_zero _ ht) h
    rw [order_power,(m.infinite hv).2.1] at he
    norm_num at he
    exact he
  rename_i hv
  have ht := le_of_not_gt hv
  have he := mon_bound (fun i => finite_root (m.roots.roots i) ht) q.1
  rw [one_pow] at he
  exact order_nonneg _ (val_mul_bound (by rw [map_pow];exact pow_le_one₀ zero_le' ht) he)

theorem differential_regular (q : Mode) : Holomorphic (differential k t z q) := by
  intro d v hv
  rw [differential,map_smul,Derivation.liftKaehlerDifferential_comp_D,smul_eq_mul,
    div_mul_eq_mul_div,mul_div_assoc]
  by_cases hd : d = 0
  · simp [hd]
  let w : Place k M := ⟨v,hv⟩
  have he := dt_divisor m hd w
  have hq := term_bound m q w
  by_cases hz : term t z q = 0
  · rw [hz,zero_mul,map_zero];exact zero_le'
  have hn := div_ne_zero (Frobenius.derivative_ne m.properties.1 hd m.separating)
    (delta_ne_zero m.roots.inj)
  have hp := Frobenius.derivative_ne m.properties.1 hd (uniformizer_outside k hv.parameter)
  apply (WithZero.log_le_log (val_ne_zero v (mul_ne_zero hz hn)) (val_ne_zero v hp)).mp
  apply neg_le_neg_iff.mp
  change placeOrder w.val (d (localParameter w.val)) ≤ placeOrder w.val (term t z q * (d t / delta z))
  rw [order_mul w.val hz hn]
  by_cases ht : 1 < w.val t
  · rw [if_pos ht] at he hq
    omega
  rw [if_neg ht] at he hq
  omega

end Interpolation

end Septic.HasseWitt
