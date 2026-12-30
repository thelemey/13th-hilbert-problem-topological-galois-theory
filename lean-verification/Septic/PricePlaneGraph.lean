import Septic.PriceSimpleSix

/-! Записка 58. §§3–4. Проверка перечисления по трём образующим и их действию на буквах. -/
namespace Septic.Price
open Equiv
namespace Plane
variable {n m : ℕ} [NeZero n] {G X B : Type} [Group G] [Monoid B]

structure Table (n m : ℕ) where
  act : Fin n → Fin m → Fin m
  step : Fin n → Fin 3 → Fin n
  parent : Fin n → Fin n
  edge : Fin n → Fin 3
  index : (Fin m → Fin m) → ℕ

namespace Table
variable {T : Table n m} {p : Fin 3 → Fin m → Fin m} {g : Fin 3 → G}

def Correct (T : Table n m) (p : Fin 3 → Fin m → Fin m) : Prop :=
  (∀ a, T.act 0 a = a) ∧ ∀ i, T.index (T.act i) = i.val ∧
  (i ≠ 0 → (T.parent i).val < i.val ∧ T.step (T.parent i) (T.edge i) = i) ∧
  ∀ j a, T.act (T.step i j) a = p j (T.act i a)

instance (T : Table n m) (p : Fin 3 → Fin m → Fin m) : Decidable (Correct T p) := by
  unfold Correct
  infer_instance

theorem Correct.induction (ht : T.Correct p) {P : Fin n → Prop} (h₀ : P 0)
    (hs : ∀ i j, P i → P (T.step i j)) (i : Fin n) : P i := by
  induction i using WellFounded.induction (measure (fun i : Fin n => i.val)).wf with
  | h i ih =>
    by_cases he : i = 0
    · exact he.symm ▸ h₀
    obtain ⟨hl,hh⟩ := (ht.2 i).2.1 he
    exact hh ▸ hs (T.parent i) (T.edge i) (ih _ hl)

theorem Correct.enumerate [Finite G] (ht : T.Correct p) (hc : Nat.card G = n)
    (r : G → X → X) (x : Fin m → X) (hi : Function.Injective x)
    (h₀ : ∀ y, r 1 y = y) (hm : ∀ a b y, r (a*b) y = r a (r b y))
    (hg : ∀ j a, r (g j) (x a) = x (p j a)) :
    ∃ e : Fin n ≃ G, e 0 = 1 ∧ ∀ i j, e (T.step i j) = g j * e i := by
  let A (i : Fin n) (b : G) := ∀ a, r b (x a) = x (T.act i a)
  have he : A 0 1 := fun a => by rw [h₀,ht.1]
  have hs (i : Fin n) (j : Fin 3) (b : G) (hb : A i b) : A (T.step i j) (g j*b) :=
    fun a => by rw [hm,hb,hg,(ht.2 i).2.2]
  have h (i : Fin n) : ∃ b, A i b :=
    ht.induction (P:=fun i => ∃ b, A i b) ⟨1,he⟩
      (by rintro i j ⟨b,hb⟩;exact ⟨_,hs i j b hb⟩) i
  choose f hf using h
  have hd {i t : Fin n} {b : G} (h₁ : A i b) (h₂ : A t b) : i = t := by
    have hh : T.act i = T.act t := funext fun a => hi ((h₁ a).symm.trans (h₂ a))
    exact Fin.ext ((ht.2 i).1.symm.trans ((congrArg T.index hh).trans (ht.2 t).1))
  have hfi : Function.Injective f := by
    intro i j heq
    exact hd (hf i) (heq.symm ▸ hf j)
  letI := Fintype.ofFinite G
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hfi,by rw [Fintype.card_fin,← Nat.card_eq_fintype_card,hc]⟩)
  have hu (i : Fin n) (b : G) (hb : A i b) : e i = b := by
    obtain ⟨t,rfl⟩ := e.surjective b
    exact congrArg e (hd hb (hf t))
  exact ⟨e,hu _ _ he,fun i j => hu _ _ (hs i j _ (hf i))⟩

end Table

end Plane

end Septic.Price
