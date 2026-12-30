import Septic.NinetyHodgeCube

/-! Записка 52. §4. Двадцать коэффициентов определяют знакопеременный тензор с нулевым стягиванием. -/
namespace Septic.Ninety
open Finset Matrix Module
open Equiv Equiv.Perm
namespace Hodge
variable {k : Type} [Field k] {s : k}

def basisTriples : Fin 20 → Triple :=
  ![(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),(1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,4,5),(2,3,4),(2,3,5),(2,4,5),(3,4,5)]

theorem basis_covers : ∀ a b c : Label, a < b → b < c → c < 6 →
    ∃ i, basisTriples i = (a,b,c) := by
  decide +kernel

def restrict (k : Type) [Field k] : cube k →ₗ[k] (Fin 20 → k) where
  toFun f i := f.val (basisTriples i).1 (basisTriples i).2.1 (basisTriples i).2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [CharZero k]

theorem restrict_injective : Function.Injective (restrict k) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro f he
  have hf : Alt f.val := f.property.1
  have small (a b c : Label) (hab : a < b) (hbc : b < c) (hc : c < 6) :
      f.val a b c = 0 := by
    obtain ⟨i,hi⟩ := basis_covers a b c hab hbc hc
    have hh := congrFun he i
    change f.val (basisTriples i).1 (basisTriples i).2.1 (basisTriples i).2.2 = 0 at hh
    rwa [hi] at hh
  have hv (a b c : Label) (hab : a < b) (hb : b < 6) (hc : c < 6) :
      f.val a b c = 0 := by
    rcases lt_trichotomy b c with h|h|h
    · exact small _ _ _ hab h hc
    · subst c; exact alt_zero (hf.2 a b b)
    rw [hf.2 a c b]
    rcases lt_trichotomy a c with h'|h'|h'
    · rw [small _ _ _ h' h hb,neg_zero]
    · subst c; rw [alt_zero (hf.1 a a b),neg_zero]
    rw [hf.1 c a b,small _ _ _ h' hab hb,neg_zero,neg_zero]
  have hw (a b c : Label) (hab : a < b) (hbc : b < c) : f.val a b c = 0 := by
    by_cases hc : c < 6
    · exact small _ _ _ hab hbc hc
    have heq : c = 6 := (show ∀ x : Label, ¬x < 6 → x = 6 by decide) c hc
    subst c
    have hh : ∑ i : Fin 7, f.val a b i = 0 := f.property.2 a b
    rw [Fin.sum_univ_castSucc,Finset.sum_eq_zero
      (fun i _ => hv a b i.castSucc hab hbc i.isLt),zero_add] at hh
    exact hh
  apply Subtype.ext
  funext a b c
  exact Alt.compare hf (show Alt (0 : Tensor k) by simp [Alt]) hw a b c

theorem cube_upper : finrank k (cube k) ≤ 20 := by
  simpa using LinearMap.finrank_le_finrank_of_injective (restrict_injective (k:=k))

end Hodge

end Septic.Ninety
