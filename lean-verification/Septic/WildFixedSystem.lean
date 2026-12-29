import Septic.WildSystems
import Septic.WildFixed
import Septic.FrobeniusObstruction

/-! Записка 56. §2. Неподвижная система для группы порядка 17ʳ, коммутирующей с A₇. -/
namespace Septic.Wild
open Finset Module Frobenius KaehlerDifferential
open scoped Classical KaehlerDifferential WithZero
variable {k L : Type} [Field k] [Field L] [Algebra k L] (τ : A7 →* (L ≃ₐ[k] L))

theorem commute_action {σ φ : L ≃ₐ[k] L} (hc : Commute σ φ) (w : Ω[L⁄k]) :
    Monodromy.action σ (Monodromy.action φ w) = Monodromy.action φ (Monodromy.action σ w) := by
  let ρ := Monodromy.acts (MonoidHom.id (L ≃ₐ[k] L))
  change ρ (σ) (ρ φ w) = ρ φ (ρ σ w)
  exact congrArg (fun e : Ω[L⁄k] ≃ₗ[k] Ω[L⁄k] => e w) (hc.map ρ).eq

variable [CharP L 17] [IsAlgClosed k] (h : CurveField k L)

include h in
theorem translate_stable (σ : L ≃ₐ[k] L) (hc : ∀ g, Commute (τ g) σ)
    (w : Forms k L) (hw : w ∈ systems τ) : translate σ w ∈ systems τ := by
  change System τ w at hw
  change System τ (fun i j => Monodromy.action σ (w i j))
  refine ⟨fun i => ?_,fun i j => ?_,fun i => ?_,fun g i j => ?_,fun i j => ?_,fun i j => ?_⟩
  · rw [hw.diag,map_zero]
  · rw [hw.skew,map_neg]
  · rw [← map_sum,hw.rows,map_zero]
  · rw [commute_action (hc g),hw.equiv]
  · exact Holomorphic.action h (hw.regular i j) σ
  exact (hw.exactForm i j).push σ.toAlgHom

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

variable [CharP k 17] {G : Type} [Group G] [Finite G] (ρ : G →* (L ≃ₐ[k] L))

include h in
theorem fixed_system (hg : IsPGroup 17 G) (hc : ∀ g u, Commute (τ g) (ρ u))
    (hv : ¬ Vanishes τ) :
    ∃ w : Forms k L, System τ w ∧ w ≠ 0 ∧
      ∀ u i j, Monodromy.action (ρ u) (w i j) = w i j := by
  unfold Vanishes at hv
  push Not at hv
  obtain ⟨x,hx,hn⟩ := hv
  obtain ⟨w,hw,hw',hf⟩ := fixed_vector hg (fun u => translate (ρ u))
    (fun x => by simp only [map_one,translate_one]) (fun u v x => by simp only [map_mul,translate_mul])
    (systems τ) (fun u => translate_stable τ h (ρ u) (fun g => hc g u)) (x:=x) hx hn
  exact ⟨w,hw,hw',fun u i j => congrFun (congrFun (hf u) i) j⟩

end Septic.Wild
