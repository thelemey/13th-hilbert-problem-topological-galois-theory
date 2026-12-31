import Septic.CurveIndexMultiplierPrime
import Septic.NinetyFourier
import Septic.Simple

/-! Записка 04. §2, лемма 3. Шестая степень любого множителя A₇ есть кограница. Следствие для показателя 49. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {A : G → V ≃ₗ[k] V} {c : G → G → kˣ} {h : G} {v : V} {t : kˣ} {m n : ℕ}
open Equiv Equiv.Perm

theorem HasMultiplier.six [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    (e : G ≃* A7) (ha : HasMultiplier A c) : MultiplierKilled c 6 := by
  letI : Finite G := Finite.of_injective _ e.injective
  have hc : Nat.card G = 2520 := (Nat.card_congr e.toEquiv).trans order_A7
  have hh (p : ℕ) (hp : p.Prime) (hd : p ∣ 2520) :
      MultiplierKilled c (2520 / p) := by
    rw [← hc]
    exact ha.prime hp (hc.symm ▸ hd)
  let t : A7 := ⟨Ninety.fourCycle,mem_alternatingGroup.mpr Ninety.fourCycle_even⟩
  have he : orderOf (e.symm t) = 4 := by
    rw [MulEquiv.orderOf_eq,← Subgroup.orderOf_coe]
    exact Ninety.fourCycle_order
  have hf := ha.index_order ⟨_,he⟩
  rw [hc] at hf
  have hu := ((hf.gcd (hh 3 (by decide) (by decide))).gcd
    (hh 5 (by decide) (by decide))).gcd (hh 7 (by decide) (by decide))
  exact hu

theorem HasMultiplier.lift_49 [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    (e : G ≃* A7) (ha : HasMultiplier A c) (h : MultiplierKilled c 49) :
    Linearizes A :=
  ha.lift ((ha.six e).gcd h)

end Septic.CurveIndex
