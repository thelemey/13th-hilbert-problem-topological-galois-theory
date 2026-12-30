import Septic.PriceLinearFive

/-! Записка 58. §5. Нормальное ядро порядка два и действие подгруппы порядка 120. -/
namespace Septic.Price
open Equiv
open scoped Classical
variable {G : Type} [Group G]

theorem normal_two (K : Subgroup G) [K.Normal] (hk : Nat.card K = 2) :
    ∃ t : G, orderOf t = 2 ∧ ∀ g : G, g*t = t*g := by
  letI : Finite K := Nat.finite_of_card_ne_zero (by rw [hk];decide)
  obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' 2 (show 2 ∣ Nat.card K by rw [hk])
  have ho := (Subgroup.orderOf_coe t).trans ht
  have hn : t.val ≠ 1 := fun h => (by decide : 2 ≠ 1) (ho.symm.trans (orderOf_eq_one_iff.mpr h))
  have hh : Nat.card {x : K // x ≠ 1} = 1 := by
    letI := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun x : K => x = 1),
      Fintype.card_subtype_eq,← Nat.card_eq_fintype_card,hk]
  haveI : Subsingleton {x : K // x ≠ 1} := (Nat.card_eq_one_iff_unique.mp hh).1
  refine ⟨t.val,ho,fun g => ?_⟩
  let u : K := ⟨MulAut.conj g t.val,(inferInstance : K.Normal).conj_mem _ t.property g⟩
  have hu : u ≠ 1 := fun h =>
    hn ((MulAut.conj g).injective ((congrArg (fun x : K => x.val) h).trans (map_one _).symm))
  have he : u = t := congrArg Subtype.val
    (Subsingleton.elim (⟨u,hu⟩ : {x : K // x ≠ 1}) ⟨t,fun h => hn (congrArg Subtype.val h)⟩)
  exact mul_inv_eq_iff_eq_mul.mp (show g*t.val*g⁻¹ = t.val from congrArg Subtype.val he)

theorem double_kernel_product {σ : G →* Perm Label} (hi : Function.Injective σ)
    (hc : Nat.card G = 120) (K : Subgroup G) [K.Normal] (hk : Nat.card K = 2) :
    Nonempty (G ≃* (Perm (Fin 2) × alternatingGroup (Fin 5))) := by
  obtain ⟨t,ht,hz⟩ := normal_two K hk
  let e := MonoidHom.ofInjective hi
  have he : Nat.card σ.range = 120 := (Nat.card_congr e.toEquiv).symm.trans hc
  have ho : orderOf (e t) = 2 := (e.orderOf_eq t).trans ht
  have hh (g : σ.range) : g*e t = e t*g := by
    obtain ⟨x,rfl⟩ := e.surjective g
    rw [← map_mul,← map_mul,hz]
  obtain ⟨d⟩ := central_product he ho hh
  exact ⟨e.trans d⟩

end Septic.Price
