import Septic.TorusParity
import Septic.HasseResidueAvoid

/-! Записка 57. §2. Инерция через нулевые вычеты и одновременное разделение конечного числа сопряжений. -/
namespace Septic.Torus
open Finset HasseWitt
open scoped Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : Type} [Group G] {σ : G →* (Ω ≃ₐ[k] Ω)}
    {V : ValuationSubring Ω} [Algebra k (Resid V)]
    (hc : ∀ c, Reduces V (algebraMap k Ω c) (algebraMap k (Resid V) c))

def preservesZero (V : ValuationSubring Ω) (σ : G →* (Ω ≃ₐ[k] Ω)) : Submonoid G where
  carrier := {g | ∀ a, Reduces V a 0 → Reduces V (σ g a) 0}
  one_mem' := by
    intro a ha
    rw [map_one]
    exact ha
  mul_mem' := by
    intro g h hg hh a ha
    rw [map_mul,AlgEquiv.mul_apply]
    exact hg _ (hh _ ha)

def inertia [Finite G] (V : ValuationSubring Ω) (σ : G →* (Ω ≃ₐ[k] Ω)) : Subgroup G where
  toSubmonoid := preservesZero V σ
  inv_mem' := by
    intro g hg
    change g⁻¹ ∈ preservesZero V σ
    rw [← one_mul g⁻¹,← pow_one g,← pow_orderOf_eq_one g,← pow_sub g (orderOf_pos g)]
    exact pow_mem hg (orderOf g - 1)

include hc

theorem inertial_of_all_residues [Finite G]
    (hs : Function.Surjective (algebraMap k (Resid V))) :
    Inertial V (σ.comp (inertia V σ).subtype) := by
  intro g a t ht
  obtain ⟨c,rfl⟩ := hs t
  have hh := ht.sub (hc c)
  rw [sub_self] at hh
  have he : Reduces V (σ g.val (a - algebraMap k Ω c)) 0 := g.property _ hh
  rw [map_sub,AlgEquiv.commutes] at he
  have hn := he.add (hc c)
  rw [sub_add_cancel,zero_add] at hn
  exact hn

theorem distinguish [Finite G] [Infinite k] (s : Finset G)
    (hs : ∀ g ∈ s, g ∉ inertia V σ) :
    ∃ a : Ω, Reduces V a 0 ∧ ∀ g ∈ s, ¬ Reduces V (σ g a) 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,Reduces.zero V,by simp⟩
  | @insert g s _ ih =>
    obtain ⟨x,hx,hxs⟩ := ih (fun h hh => hs h (mem_insert_of_mem hh))
    have hg : ¬ ∀ a, Reduces V a 0 → Reduces V (σ g a) 0 := hs g (mem_insert_self ..)
    push_neg at hg
    obtain ⟨y,hy,hgy⟩ := hg
    have hl : BaseLifts k k V := fun c => ⟨c,hc c⟩
    have hm (i : ↥(insert g s)) : ¬ (Reduces V (σ i.val x) 0 ∧ Reduces V (σ i.val y) 0) := by
      intro hi
      rcases mem_insert.mp i.property with h|h
      · exact hgy (h ▸ hi.2)
      exact hxs _ h hi.1
    obtain ⟨c,_,hr,ha⟩ := hl.avoid _ _ hm
    refine ⟨x + algebraMap k Ω c * y,by simpa using hx.add (hr.mul hy),fun i hi => ?_⟩
    rw [map_add,map_mul,AlgEquiv.commutes]
    exact ha ⟨i,hi⟩

end Septic.Torus
