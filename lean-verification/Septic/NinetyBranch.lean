import Septic.NinetyMultiplicity
import Septic.NinetyZero

/-! Записка 52. Геометрическая сигнатура полиномиального отображения над конечными значениями. -/
namespace Septic.Ninety
open Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] [CharZero F] {l t x y s : F}

structure BranchPair (l a b : F) : Prop where
  diff : a ≠ b
  fact : ∀ t, q l t = 7*(t-a)*(t-b)

theorem Parameter.pair [IsAlgClosed F] (h : Parameter l) : ∃ a b, BranchPair l a b := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq ((6*l+5)^2-112*l) (by decide : 0 < 2)
  refine ⟨(6*l+5+r)/14,(6*l+5-r)/14,?_,?_⟩
  · intro he
    have hu : r = 0 := by linear_combination 7*he
    exact h.disc_ne (by rw [← hr,hu];norm_num)
  intro z
  unfold q
  linear_combination hr/28

variable {a b : F}

theorem BranchPair.roots (p : BranchPair l a b) (t : F) :
    q l t = 0 ↔ t = a ∨ t = b := by
  rw [p.fact]
  norm_num [sub_eq_zero]

theorem Parameter.second_fiber (h : Parameter l) (p : BranchPair l a b) :
    (poly l (branch l)).rootMultiplicity a = 2 ∧
    (poly l (branch l)).rootMultiplicity b = 2 ∧
    ∀ t, f l t = branch l → t ≠ a → t ≠ b →
      (poly l (branch l)).rootMultiplicity t = 1 := by
  refine ⟨h.double ((p.roots _).mpr (.inl rfl)),h.double ((p.roots _).mpr (.inr rfl)),?_⟩
  intro t ht ha hb
  rw [h.index ht h.branch_ne,if_neg (mt (p.roots _).mp (not_or.mpr ⟨ha,hb⟩))]

theorem Parameter.ordinary (h : Parameter l) (hs : s ≠ 0) (hv : s ≠ branch l)
    (ht : f l t = s) : (poly l s).rootMultiplicity t = 1 :=
  multiplicity_one (root_iff.mpr ht) (simple h hs hv ht)

end Septic.Ninety
