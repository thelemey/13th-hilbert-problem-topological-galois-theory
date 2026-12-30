import Septic.CostExponent

/-! Записка 60. §3. Покомпонентное уменьшение порядков в произведении циклических групп. -/
namespace Septic.Cost
open Finset Subgroup
open scoped Classical
variable {A : Type} [CommGroup A] [Finite A] {ι : Type} [Fintype ι]
    {q d n : ℕ} {m l : ι → ℕ} {S : Finset ι}

abbrev Cycles {ι : Type} (m : ι → ℕ) := (i : ι) → Multiplicative (ZMod (m i))

theorem cycles_card (m : ι → ℕ) : Nat.card (Cycles m) = ∏ i, m i := by
  rw [Nat.card_pi]
  refine prod_congr rfl fun i _ => ?_
  exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)

omit [Fintype ι] in
theorem cycles_exponent (h : ∀ i, m i ∣ q) (a : Cycles m) : a^q = 1 := by
  funext i
  rw [Pi.pow_apply]
  apply Multiplicative.toAdd.injective
  change q • (a i).toAdd = 0
  obtain ⟨r,hr⟩ := h i
  rw [hr,mul_comm,mul_smul,nsmul_eq_mul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,mul_zero]

def modCycles (h : ∀ i, l i ∣ m i) : Cycles m →* Cycles l where
  toFun a i := Multiplicative.ofAdd (ZMod.castHom (h i) (ZMod (l i)) (a i).toAdd)
  map_one' := by
    funext i
    change Multiplicative.ofAdd (ZMod.castHom (h i) (ZMod (l i)) 0) = 1
    rw [map_zero];rfl
  map_mul' a b := by
    funext i
    change Multiplicative.ofAdd (ZMod.castHom (h i) (ZMod (l i))
      ((a i).toAdd+(b i).toAdd)) = _
    rw [map_add];rfl

omit [Fintype ι] in
theorem modCycles_onto (h : ∀ i, l i ∣ m i) : Function.Surjective (modCycles h) := by
  intro b
  choose a ha using fun i => ZMod.castHom_surjective (h i) (b i).toAdd
  exact ⟨fun i => Multiplicative.ofAdd (a i),funext fun i => congrArg Multiplicative.ofAdd (ha i)⟩

theorem cycles_factor [∀ i, NeZero (l i)] (e : A ≃* Cycles m)
    (h : ∀ i, l i ∣ m i) (hl : ∀ i, l i ∣ q) (hq : 0 < q)
    (hc : ∏ i, l i = q^d*n) (B : Subgroup A) (hr : Group.rank B ≤ d) :
    n ∣ B.index := by
  let f := (modCycles h).comp e.toMonoidHom
  have hf : Function.Surjective f := (modCycles_onto h).comp e.surjective
  have hh : Group.rank (B.map f) ≤ d :=
    (Group.rank_le_of_surjective (f.subgroupMap B) (f.subgroupMap_surjective B)).trans hr
  have he := index_exponent hq (cycles_exponent hl) ((cycles_card l).trans hc) (B.map f) hh
  exact he.trans (B.index_map_dvd hf)

end Septic.Cost
