import Septic.PriceJMHyperplane

/-! Записка 58. §8. Сюръективность на неприводимую компоненту и явный изоморфизм. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
open Equiv.Perm
variable {ρ : G →* Module.End k V} {p : G →* S} {χ : G →* k} {u : Letter → V}

def StandardModel (ρ : G →* Module.End k V) (p : G →* S) (χ : G →* k) : Prop :=
  ∃ e : aug k ≃ₗ[k] V, ∀ (g : G) (x : aug k),
    ρ g (e x) = χ g • e ⟨(fun i => x.val ((p g)⁻¹ i)),aug_moved (p g) x.val x.property⟩

theorem StandardModel.dimension (h : StandardModel ρ p χ) : finrank k V = 6 := by
  obtain ⟨e,_⟩ := h
  rw [← e.finrank_eq,aug_rank]

theorem Irred.no_line (hr : Irred ρ) (hd : 1 < finrank k V) (hv : v ≠ 0)
    (he : ∀ g, ρ g v = χ g • v) : False := by
  have hh : ∀ (g : G) (w : V), w ∈ (k ∙ v) → ρ g w ∈ (k ∙ v) := by
    intro g w hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul,he,smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  rcases hr _ hh with h|h
  · have hm : v ∈ (k ∙ v) := Submodule.mem_span_singleton_self _
    rw [h,Submodule.mem_bot] at hm
    exact hv hm
  have hx : finrank k (k ∙ v) = 1 := finrank_span_singleton hv
  rw [h,finrank_top] at hx
  omega

theorem Columns.standard [CharZero k] (hu : Columns ρ p χ u) (hp : EvenAction p χ)
    (hr : Irred ρ) (hd : 1 < finrank k V) (hn : ∃ i, u i ≠ 0) :
    StandardModel ρ p χ := by
  have hne : ∃ i j, u i ≠ u j := by
    by_contra! h
    obtain ⟨i,hi⟩ := hn
    exact hr.no_line (χ:=χ) hd hi fun g => by rw [hu g i,h (p g i) i]
  let T := (synthesis u).domRestrict (aug k)
  have he (g : G) (x : aug k) :
      ρ g (T x) = χ g • T ⟨(fun i => x.val ((p g)⁻¹ i)),aug_moved (p g) x.val x.property⟩ :=
    hu.compatible g _
  have hm : ∀ g v, v ∈ LinearMap.range T → ρ g v ∈ LinearMap.range T := by
    rintro g _ ⟨x,rfl⟩
    rw [he]
    exact Submodule.smul_mem _ _ ⟨_,rfl⟩
  have hi : Function.Injective T := hu.independent hp hne
  have hs : Function.Surjective T := by
    apply LinearMap.range_eq_top.mp
    rcases hr _ hm with h|h
    · have hT := LinearMap.range_eq_bot.mp h
      obtain ⟨i,j,hij⟩ := hne
      let x : aug k := ⟨spike i 1 - spike j 1,by
        change total k (spike i 1 - spike j 1) = 0
        rw [map_sub,total_spike,total_spike,sub_self]⟩
      have hx : T x = 0 := by rw [hT];rfl
      change synthesis u (spike i (1:k) - spike j 1) = 0 at hx
      rw [map_sub,synthesis_spike,synthesis_spike] at hx
      exact False.elim (hij (sub_eq_zero.mp hx))
    exact h
  exact ⟨LinearEquiv.ofBijective T ⟨hi,hs⟩,he⟩

end JM

end Septic.Price
