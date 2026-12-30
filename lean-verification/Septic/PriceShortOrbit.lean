import Septic.PriceOrbitSum

/-! Записка 58. §§3, 9. Общие нули подсистемы и инвариантные эффективные дивизоры малой степени. -/
namespace Septic.Price
open Finset MulAction
open scoped Classical
variable {X H : Type} [Group H] [Finite H] [MulAction H X]
    {f : X → ℕ} {S : Finset X} {d : ℕ}

theorem full_orbit_le (f : X → ℕ) {x : X} (hs : ∀ g : H, g • x ∈ S)
    (hx : ∀ g : H, 0 < f (g • x)) :
    Nat.card (orbit H x) ≤ ∑ y ∈ S, f y := by
  let O := orbit H x
  letI : Finite O := Finite.finite_mulAction_orbit x
  letI : Fintype O := Fintype.ofFinite O
  let T := O.toFinset
  have hp (y) (hy : y ∈ T) : 0 < f y := by
    obtain ⟨g,rfl⟩ := Set.mem_toFinset.mp hy
    exact hx g
  have hl : T ⊆ S := by
    intro y hy
    obtain ⟨g,rfl⟩ := Set.mem_toFinset.mp hy
    exact hs g
  calc
    _ = ∑ _y ∈ T, (1:ℕ) := by change Nat.card O = _;simp [T,Nat.card_eq_fintype_card]
    _ ≤ ∑ y ∈ T, f y := sum_le_sum hp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hl (fun _ _ _ => Nat.zero_le _)

theorem one_orbit (f : X → ℕ) (hf : ∀ g : H, ∀ x, f (g • x) = f x)
    (hd : ∀ x : X, d ≤ Nat.card (orbit H x))
    (hs : ∀ x, 0 < f x → x ∈ S) (hp : 0 < ∑ x ∈ S, f x)
    (hm : ∑ x ∈ S, f x < 2*d) :
    ∃ x : X, ∑ y ∈ S, f y = Nat.card (orbit H x) := by
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  let O := orbit H x
  letI : Finite O := Finite.finite_mulAction_orbit x
  letI : Fintype O := Fintype.ofFinite O
  let T := O.toFinset
  have ht (y) : y ∈ T ↔ ∃ g : H, g • x = y := by
    rw [show T = O.toFinset from rfl,Set.mem_toFinset];rfl
  have he (y) (hy : y ∈ T) : f y = f x := by
    obtain ⟨g,rfl⟩ := (ht y).mp hy
    exact hf g _
  have hl : T ⊆ S := fun y hy => hs y (by rw [he y hy];omega)
  have hc : T.card = Nat.card O := by simp [T,Nat.card_eq_fintype_card]
  have hv : ∑ y ∈ T, f y = Nat.card O * f x := by
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,hc,Nat.cast_id]
  have hx' : d ≤ Nat.card O := hd x
  rw [← sum_sdiff hl,hv] at hm
  have ho : f x = 1 := by
    by_contra hn
    have := Nat.mul_le_mul hx' (show 2 ≤ f x by omega)
    omega
  rw [ho,mul_one] at hm
  have hz : ∑ y ∈ S \ T, f y = 0 := by
    apply sum_eq_zero
    intro y hy
    by_contra hn
    have hg (g : H) : 0 < f (g • y) := by rw [hf];omega
    have hs' (g : H) : g • y ∈ S \ T := by
      refine mem_sdiff.mpr ⟨hs _ (hg g),fun h => ?_⟩
      obtain ⟨r,hr⟩ := (ht _).mp h
      exact (mem_sdiff.mp hy).2 ((ht _).mpr ⟨g⁻¹*r,by rw [mul_smul,hr,inv_smul_smul]⟩)
    have hw := full_orbit_le f hs' hg
    have := hd y
    omega
  exact ⟨x,by rw [← sum_sdiff hl,hv,hz,ho,mul_one,zero_add]⟩

end Septic.Price
