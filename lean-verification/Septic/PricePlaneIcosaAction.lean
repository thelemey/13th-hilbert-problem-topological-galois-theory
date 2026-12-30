import Septic.PricePlaneIcosaGraph

/-! Записка 58. §§3–4. Перечисление A₅ по трём перестановкам. -/
namespace Septic.Price
open Equiv Equiv.Perm
namespace Plane
namespace Icosa
abbrev A := alternatingGroup (Fin 5)

def pair (a b c d : Fin 5) (ha : a ≠ b) (hb : c ≠ d) : A :=
  ⟨swap a b * swap c d,by
    rw [mem_alternatingGroup,map_mul,sign_swap ha,sign_swap hb,neg_mul_neg,one_mul]⟩

def gen : Fin 3 → A :=
  ![pair 1 2 2 3 (by decide) (by decide),pair 1 2 3 4 (by decide) (by decide),
    pair 0 1 3 4 (by decide) (by decide)]

theorem order : Nat.card A = 60 := by
  rw [A,nat_card_alternatingGroup,Nat.card_fin]
  decide

theorem enumerate : ∃ f : Fin 60 ≃ A, f 0 = 1 ∧ ∀ i j, f (table.step i j) = gen j * f i := by
  exact correct.enumerate order (fun g i => g.val i) id Function.injective_id
    (fun _ => rfl) (fun _ _ _ => rfl)
    (by change ∀ j i, (gen j).val i = labels j i;decide +kernel)

end Icosa

end Plane

end Septic.Price
