import Septic.CostFourier
import Septic.CostIndices

/-! Записка 60. §3. Порядок абелевой группы ограниченного ранга и показателя. -/
namespace Septic.Cost
open Finset Subgroup
open scoped Classical
variable {A : Type} [CommGroup A] [Finite A] {ι : Type} [Fintype ι]
    {q d n : ℕ} {m l : ι → ℕ} {S : Finset ι}

theorem order_divides {B : Type} [Group B] {G : Type} [Group G] (f : B →* G)
    (hf : Function.Surjective f) : Nat.card G ∣ Nat.card B := by
  have he := f.ker.index_dvd_card
  rwa [Subgroup.index_ker,f.range_eq_top_of_surjective hf,Subgroup.card_top] at he

theorem exponent_bound (hq : 0 < q) (h : ∀ a : A, a^q = 1) (hr : Group.rank A ≤ d) :
    Nat.card A ∣ q^d := by
  obtain ⟨T,ht,hs⟩ := Group.rank_spec A
  letI : NeZero q := ⟨hq.ne'⟩
  let D := Multiplicative (T → ZMod q)
  let f : D →* A := {
    toFun := fun a => ∏ i : T, i.val ^ (a.toAdd i).val
    map_one' := by
      change (∏ i : T, i.val ^ (0 : ZMod q).val) = 1
      simp
    map_mul' := fun a b => by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      change i.val ^ (a.toAdd i + b.toAdd i).val = _
      rw [ZMod.val_add,periodic_power _ (h _),pow_add] }
  have hf : Function.Surjective f := by
    apply MonoidHom.range_eq_top.mp
    apply top_le_iff.mp
    rw [← hs]
    apply (Subgroup.closure_le _).mpr
    intro a ha
    let j : T := ⟨a,ha⟩
    refine ⟨Multiplicative.ofAdd (fun i : T => if i = j then (1:ZMod q) else 0),?_⟩
    change (∏ i : T, i.val ^ (if i = j then (1:ZMod q) else 0).val) = a
    rw [prod_eq_single_of_mem j (mem_univ _),if_pos rfl]
    · have he : (1:ZMod q).val = 1 % q := by simpa using ZMod.val_natCast q 1
      rw [he,periodic_power _ (h _),pow_one]
    intro i _ hi
    simp [hi]
  have hc : Nat.card D = q ^ T.card := by
    rw [Nat.card_congr (Multiplicative.toAdd : D ≃ (T → ZMod q)),Nat.card_fun,
      Nat.card_zmod,Nat.card_eq_fintype_card,Fintype.card_coe]
  have hh := order_divides f hf
  rw [hc,ht] at hh
  exact hh.trans (Nat.pow_dvd_pow q hr)

theorem index_exponent (hq : 0 < q) (h : ∀ a : A, a^q = 1)
    (hc : Nat.card A = q^d*n) (B : Subgroup A) (hr : Group.rank B ≤ d) :
    n ∣ B.index := by
  have hh := exponent_bound hq (fun a : B => Subtype.ext (h a.val)) hr
  apply Nat.dvd_of_mul_dvd_mul_left (pow_pos hq d)
  rw [← hc,← B.card_mul_index]
  exact Nat.mul_dvd_mul_right hh _

end Septic.Cost
