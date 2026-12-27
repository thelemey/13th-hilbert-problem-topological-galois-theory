import Mathlib.RingTheory.Valuation.LocalSubring

/-! Записка 44, §§2, 4–6. Специализация элемента поля без выбора
значений для дробей, имеющих полюс. -/
namespace Septic
open IsLocalRing
variable {M : Type} [Field M]

abbrev Resid (V : ValuationSubring M) := ResidueField V

def Reduces (V : ValuationSubring M) (x : M) (u : Resid V) : Prop :=
  ∃ a : V, V.subtype a = x ∧ residue V a = u

namespace Reduces
variable {V : ValuationSubring M} {x y : M} {u v : Resid V}

theorem unique (h : Reduces V x u) (h' : Reduces V x v) : u = v := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  rw [show b = a from Subtype.ext hb]

theorem zero (V : ValuationSubring M) : Reduces V 0 0 :=
  ⟨0,map_zero _,map_zero _⟩

theorem one (V : ValuationSubring M) : Reduces V 1 1 :=
  ⟨1,map_one _,map_one _⟩

theorem ofNat (V : ValuationSubring M) (n : ℕ) [n.AtLeastTwo] :
    Reduces V (OfNat.ofNat n) (OfNat.ofNat n) :=
  ⟨OfNat.ofNat n,map_ofNat _ n,map_ofNat _ n⟩

theorem ne_zero (h : Reduces V x u) (hu : u ≠ 0) : x ≠ 0 :=
  fun hx => hu (h.unique (hx.symm ▸ zero V))

theorem add (h : Reduces V x u) (h' : Reduces V y v) : Reduces V (x+y) (u+v) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  exact ⟨a+b,map_add _ _ _,map_add _ _ _⟩

theorem sub (h : Reduces V x u) (h' : Reduces V y v) : Reduces V (x-y) (u-v) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  exact ⟨a-b,map_sub _ _ _,map_sub _ _ _⟩

theorem mul (h : Reduces V x u) (h' : Reduces V y v) : Reduces V (x*y) (u*v) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  exact ⟨a*b,map_mul _ _ _,map_mul _ _ _⟩

theorem pow (h : Reduces V x u) (n : ℕ) : Reduces V (x^n) (u^n) := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨a^n,map_pow _ _ _,map_pow _ _ _⟩

theorem inv (h : Reduces V x u) (hu : u ≠ 0) : Reduces V x⁻¹ u⁻¹ := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp ((residue_ne_zero_iff_isUnit a).mp hu)
  refine ⟨b,?_,?_⟩
  · exact eq_inv_of_mul_eq_one_right (by rw [← map_mul,hb,map_one])
  · exact eq_inv_of_mul_eq_one_right (by rw [← map_mul,hb,map_one])

theorem div (h : Reduces V x u) (h' : Reduces V y v) (hv : v ≠ 0) :
    Reduces V (x/y) (u/v) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (h'.inv hv)

theorem sum {ι : Type} (s : Finset ι) {x : ι → M} {u : ι → Resid V}
    (h : ∀ i, Reduces V (x i) (u i)) : Reduces V (∑ i ∈ s, x i) (∑ i ∈ s, u i) := by
  choose a ha hb using h
  exact ⟨∑ i ∈ s, a i,by simp only [map_sum,ha],by simp only [map_sum,hb]⟩

end Reduces
end Septic
