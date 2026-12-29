import Septic.NinetyLayout
import Septic.NinetyMarked

/-! Записка 52. Значение отмеченной суммы на особой метке и делимость остальных значений. -/
namespace Septic.Ninety
open Finset Polynomial Equiv
open scoped Classical
variable {k : Type} [Field k] {l : k} {u : Label → k} {d a b i j r : Label}
    {H : Subgroup (Perm Label)} {T : Label → Finset (Label × Label)}

variable (h : Layout l u d a b)
include h

theorem unit_pair (hj : u j = 1) (hr : u r = 1) (hne : j ≠ r) :
    Matches j r a b := by
  rw [h.unit] at hj hr
  rcases hj with rfl|rfl <;> rcases hr with rfl|rfl <;> simp_all [Matches]

theorem marked_two : products (marked H d a b d) u = 2 := by
  have ha := (h.unit a).mpr (.inl rfl)
  have hb := (h.unit b).mpr (.inr rfl)
  have hn : (a,b) ≠ (b,a) := fun he => h.diff (congrArg Prod.fst he)
  have hs : ({(a,b),(b,a)} : Finset (Label × Label)) ⊆ marked H d a b d := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact marked_iff.mpr ⟨1,H.one_mem,rfl,.inl ⟨rfl,rfl⟩⟩
    exact marked_iff.mpr ⟨1,H.one_mem,rfl,.inr ⟨rfl,rfl⟩⟩
  rw [products,← sum_subset hs]
  · rw [sum_insert (show (a,b) ∉ ({(b,a)} : Finset (Label × Label)) by simpa only [mem_singleton] using hn),sum_singleton]
    norm_num [ha,hb]
  rintro ⟨j,r⟩ hj hr
  obtain ⟨h₁,h₂,h₃⟩ := marked_distinct h.diff h.first h.second hj
  rcases h.options j with he|he|he
  · simp [he]
  · rcases h.options r with ht|ht|ht
    · simp [ht]
    · exfalso
      apply hr
      simpa [Matches] using unit_pair h he ht h₃
    exact (h₂ ((h.special r).mp ht).symm).elim
  exact (h₁ ((h.special j).mp he).symm).elim

theorem marked_integral [CharZero k] (hl : Parameter l) (hn : (a,b) ∉ marked H d a b i) :
    IsIntegral ℤ (products (marked H d a b i) u / l) := by
  rw [products,div_eq_mul_inv,Finset.sum_mul]
  apply IsIntegral.sum
  rintro ⟨j,r⟩ hp
  have hd := (marked_distinct h.diff h.first h.second hp).2.2
  have hu : ¬ (u j = 1 ∧ u r = 1) := by
    rintro ⟨hj,hr⟩
    obtain ⟨g,hg,hgi,hm⟩ := marked_iff.mp hp
    apply hn
    refine marked_iff.mpr ⟨g,hg,hgi,?_⟩
    have hh := unit_pair h hj hr hd
    rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold Matches at * <;> tauto
  have hv : ¬ (u j = l ∧ u r = l) := by rw [h.special,h.special]; exact fun ht => hd (ht.1.trans ht.2.symm)
  rcases h.options j with hj|hj|hj <;> rcases h.options r with hr|hr|hr <;>
    simp [hj,hr,hl.ne_zero] at hu hv ⊢ <;> first | exact isIntegral_zero | exact isIntegral_one

end Septic.Ninety
