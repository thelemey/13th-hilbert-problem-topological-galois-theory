import Septic.WildResidueDigits
import Septic.NinetyValue

/-! Записка 56. §2. Вычет после Картье и невозможность простого полюса у точной формы. -/
namespace Septic.Wild
open Finset Module Frobenius KaehlerDifferential
open scoped Classical KaehlerDifferential WithZero
variable {k K : Type} [Field k] [Field K] [Algebra k K] [CharP K 17] [IsAlgClosed k]
    (h : CurveField k K) {v : Valuation K ℤᵐ⁰} {t : K} {d : Derivation k K K}
    {ω : Ω[K⁄k]}

open Pic Ninety

include h in
theorem cartier_residue {w : Place k K} (hp : UniformizerAt w.val t) (hd : d t = 1)
    {r : k} (hr : Value w (d.liftKaehlerDifferential ω * t) r) :
    ∃ b : k, b^17 = r ∧ Value w (d.liftKaehlerDifferential (Cartier h ω) * t) b := by
  have hi : w.val (d.liftKaehlerDifferential ω * t) ≤ 1 := by
    simpa only [sub_add_cancel] using w.val.map_add_le (value_iff.mp hr).le (w.property.2 r)
  obtain ⟨c,hc,he,hu⟩ := pole_expansion h hp hd hi
  obtain ⟨b,hb⟩ := value_exists h (w:=w) hu
  have hz : Value w (c*t) 0 := by
    rw [value_iff,map_zero,sub_zero,map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right hc zero_le' hp.small
  rw [he] at hr
  exact ⟨b,by simpa only [zero_add] using Ninety.unique (vadd hz (vpow hb 17)) hr,hb⟩

include h in
theorem exact_at_most_simple (hp : UniformizerAt v t) (hd : d t = 1)
    (he : Exact ω) (hi : v (d.liftKaehlerDifferential ω * t) ≤ 1) :
    v (d.liftKaehlerDifferential ω) ≤ 1 := by
  obtain ⟨c,hc,hh,_⟩ := pole_expansion h hp hd hi
  rw [(Cartier.kernel h).mpr he,map_zero,zero_mul,zero_pow (by decide : 17 ≠ 0),add_zero] at hh
  rwa [mul_right_cancel₀ hp.1 hh]

include h in
theorem exact_pole_order (hv : CurvePlace k v) (hp : UniformizerAt v t)
    (hd : d t = 1) (he : Exact ω) (ho : -1 ≤ placeOrder v (d.liftKaehlerDifferential ω)) :
    ∀ δ : Derivation k K K, v (δ.liftKaehlerDifferential ω) ≤ v (δ (localParameter v)) := by
  have hi : v (d.liftKaehlerDifferential ω * t) ≤ 1 := by
    by_cases hz : d.liftKaehlerDifferential ω = 0
    · rw [hz,zero_mul,map_zero];exact zero_le'
    by_contra! hh
    have hu := order_of_pole v hh
    rw [order_mul v hz hp.1,hp.2] at hu
    omega
  have hh := exact_at_most_simple h hp hd he hi
  intro δ
  rw [normalized_evaluation h hd ω,map_smul,Derivation.liftKaehlerDifferential_comp_D,smul_eq_mul]
  exact val_mul_bound hh (local_bound h hv hv.parameter δ hp.small.le)

end Septic.Wild
