import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Записка 58. §6. Неподвижный смежный класс для элемента простого порядка. -/
namespace Septic.Price


theorem conjugate_in_subgroup {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (H : Subgroup G) {s : G} (hs : orderOf s = p) (hi : ¬ p ∣ H.index) :
    ∃ g : G, g * s * g⁻¹ ∈ H := by
  let P := Subgroup.zpowers s
  have hp : IsPGroup p P := IsPGroup.of_card (n:=1) (by
    unfold P
    rw [Nat.card_zpowers,hs,pow_one])
  obtain ⟨q,hq⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card (G ⧸ H)
    (by rwa [← Subgroup.index_eq_card])
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  have he : (↑(s*g) : G ⧸ H) = ↑g := hq (⟨s,Subgroup.mem_zpowers s⟩ : P)
  exact ⟨g⁻¹,by rw [inv_inv,mul_assoc]; exact QuotientGroup.eq.mp he.symm⟩

end Septic.Price
