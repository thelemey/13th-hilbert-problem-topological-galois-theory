import Septic.TorusRankMap
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Rank

/-! Записка 60. §3. Явные образующие абелевой группы по модулю p-х степеней. -/
namespace Septic.Cost
open Finset Torus Module
open scoped Classical
variable {G : Type} [CommGroup G] [Finite G] {p d n : ℕ}

def SmallQuotients (G : Type) [Group G] (d : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), RankMap p G n → n ≤ d

theorem quotient_basis {p : ℕ} [Fact p.Prime] (Q : Type) [AddCommGroup Q]
    [Module (ZMod p) Q] [Finite Q] :
    ∃ (r : ℕ), Nonempty (Q ≃+ Columns p r) := by
  letI : Module.Finite (ZMod p) Q := Module.Finite.of_finite
  let r := finrank (ZMod p) Q
  exact ⟨r,⟨(LinearEquiv.ofFinrankEq (R:=ZMod p) Q (Columns p r)
    (by rw [finrank_pi,Fintype.card_fin])).toAddEquiv⟩⟩

theorem elementary_quotient (G : Type) [CommGroup G] [Finite G] (p : ℕ) [Fact p.Prime] :
    ∃ (n : ℕ) (π : RankMap p G n), ∀ g, π.p g = 0 → ∃ x, x^p = g := by
  let N := (powMonoidHom (α:=G) p).range
  let Q := Additive (G ⧸ N)
  let f := QuotientGroup.mk' N
  have he (x : Q) : p • x = 0 := by
    obtain ⟨a,rfl⟩ := (Additive.ofMul : (G ⧸ N) ≃ Q).surjective x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N a
    rw [← ofMul_pow,← map_pow]
    have hn : f (g^p) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨g,rfl⟩
    rw [show QuotientGroup.mk' N (g^p) = 1 from hn]
    rfl
  letI : Module (ZMod p) Q := AddCommGroup.zmodModule he
  obtain ⟨r,⟨e⟩⟩ := quotient_basis (p:=p) Q
  let π : RankMap p G r := {
    p := fun g => e (Additive.ofMul (f g))
    mul := fun g h => by rw [map_mul,ofMul_mul,map_add]
    onto := e.surjective.comp (Additive.ofMul.surjective.comp (QuotientGroup.mk'_surjective N)) }
  refine ⟨r,π,fun g hg => ?_⟩
  have hh : f g = 1 := Additive.ofMul.injective (e.injective (hg.trans (map_zero e).symm))
  exact (QuotientGroup.eq_one_iff _).mp hh

omit [Finite G] in
theorem map_product {ι : Type} (π : RankMap p G n) (s : Finset ι) (x : ι → G) :
    π.p (∏ i ∈ s, x i) = ∑ i ∈ s, π.p (x i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,π.one]
  | @insert a s ha ih => rw [prod_insert ha,sum_insert ha,π.mul,ih]

theorem prime_generators (h : SmallQuotients G d) (p : ℕ) [Fact p.Prime] :
    ∃ x : Fin d → G, ∀ H : Subgroup G, (∀ a, a^p ∈ H) → (∀ i, x i ∈ H) → H = ⊤ := by
  obtain ⟨n,π,hπ⟩ := elementary_quotient G p
  have hn := h p n π
  choose z hz using fun i : Fin n => π.onto (fun j => if j = i then 1 else 0)
  let x (i : Fin d) := if hi : i.val < n then z ⟨i.val,hi⟩ else 1
  refine ⟨x,fun H hp hx => eq_top_iff.mpr fun g _ => ?_⟩
  have hm (i : Fin n) : z i ∈ H := by simpa [x] using hx (Fin.castLE hn i)
  let b := ∏ i : Fin n, z i ^ (π.p g i).val
  have hb : b ∈ H := H.prod_mem fun i _ => H.pow_mem (hm i) _
  have he : π.p b = π.p g := by
    unfold b
    rw [map_product]
    funext j
    simp only [sum_apply,π.power,Pi.smul_apply,hz,← Nat.cast_smul_eq_nsmul (R:=ZMod p),
      ZMod.natCast_zmod_val,smul_eq_mul]
    simp
  have hh : π.p (g/b) = 0 := by
    apply add_right_cancel (b:=π.p b)
    rw [← π.mul,div_mul_cancel,zero_add,he]
  obtain ⟨a,ha⟩ := hπ _ hh
  have hv := H.mul_mem (ha ▸ hp a : g/b ∈ H) hb
  rwa [div_mul_cancel] at hv

end Septic.Cost
