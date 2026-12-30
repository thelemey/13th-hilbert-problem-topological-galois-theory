import Septic.PriceElementaryValues
import Septic.PriceStandard
import Septic.CostConeMoments

/-! Записка 58. §9. Нулевой дивизор eⱼ и переход к степенным суммам. -/
namespace Septic.Price
open Finset Module
open scoped Classical WithZero
namespace Elementary
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
variable {x : Fin 7 → D} {H : Type} [Group H] [MulAction H (Point k D)]

theorem zeros [CharZero D] [IsAlgClosed k] (h : CurveField k D)
    (hd : Degree k f m) (hs : SignedCoordinates (k:=k) H f x)
    (hz : e x n ≠ 0) : Realized H (Point k D) (n*m) := by
  refine realizes h (hd.times n) hz (e_section hs.1 n)
    (fun g w => by simp only [timesDiv,hs.2.1]) ?_
  intro g w
  obtain ⟨σ,p,c,hσ,hc,he⟩ := hs.2.2 g w
  rw [hσ,e_twist σ p c he,map_mul,map_pow,hc,one_pow,one_mul]

theorem vanish [CharZero D] [IsAlgClosed k] (h : CurveField k D)
    (hd : Degree k f m) (hs : SignedCoordinates (k:=k) H f x)
    (hb : ∀ j, 0 < j → j ≤ 6 → ¬ Realized H (Point k D) (j*m)) :
    ∀ j, 0 < j → j ≤ 6 → e x j = 0 := by
  intro j hj hu
  by_contra hn
  exact hb _ hj hu (zeros h hd hs hn)

def Common (x : Fin 7 → D) := ∀ j, 0 < j → j ≤ 6 → e x j = 0

theorem Common.moments (h : Common x) : Cost.Moments 6 x := by
  apply Cost.moments_of_rev
  intro i
  rw [Cost.rev_eval D x (by omega),eval_e,h _ (by omega) (by omega),mul_zero]

theorem seventh (x : Fin 7 → D) : e x 7 = ∏ i, x i := by
  have he : powersetCard 7 (univ : Finset (Fin 7)) = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin 7))
  rw [e_sum,he,sum_singleton]

theorem top_nonzero [CharZero D] [IsAlgClosed k] (h : CurveField k D)
    (hd : Degree k f m) (hs : SignedCoordinates (k:=k) H f x)
    (hn : ∀ i, x i ≠ 0) : Realized H (Point k D) (7*m) := by
  apply zeros h hd hs
  rw [seventh]
  exact prod_ne_zero_iff.mpr (fun i _ => hn i)

end Elementary

end Septic.Price
