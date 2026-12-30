import Septic.PriceJMStandard
import Septic.PriceNoAltSix
import Septic.PriceFiveWeights

/-! Записка 58. §8. Малые размерности в S₅ и S₆. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
open Equiv.Perm
variable {ρ : G →* Module.End k V} {p : G →* S} {χ : G →* k} {u : Letter → V}

variable [IsAlgClosed k] [FiniteDimensional k V]

theorem Irred.on_alternating {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {r : Perm ι →* Module.End k V} (hr : Irred r) (hd : 1 < finrank k V) :
    r.comp (alternatingGroup ι).subtype ≠ 1 := by
  intro he
  haveI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank k V)
  have he' (g : Perm ι) (hg : sign g = 1) : r g = 1 :=
    DFunLike.congr_fun he (⟨g,mem_alternatingGroup.mpr hg⟩ : alternatingGroup ι)
  obtain ⟨s,hs⟩ := sign_surjective ι (-1)
  obtain ⟨u,hu⟩ := Module.End.exists_eigenvalue (r s)
  obtain ⟨v,hv⟩ := hu.exists_hasEigenvector
  have hh (g : Perm ι) : ∃ c : k, r g v = c • v := by
    rcases Int.units_eq_one_or (sign g) with h|h
    · exact ⟨1,by rw [he' _ h,Module.End.one_apply,one_smul]⟩
    have hg : r g = r s := by
      have hh := he' (s⁻¹*g) (by rw [map_mul,map_inv,h,hs,inv_mul_cancel])
      rw [← mul_inv_cancel_left s g,map_mul,hh,mul_one]
    exact ⟨u,by rw [hg];exact hv.apply_eq_smul⟩
  have ha : ∀ (g : Perm ι) (w : V), w ∈ (k ∙ v) → r g w ∈ (k ∙ v) := by
    intro g w hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    obtain ⟨d,hg⟩ := hh g
    rw [map_smul,hg,smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  rcases hr _ ha with h|h
  · have hm : v ∈ (k ∙ v) := Submodule.mem_span_singleton_self _
    rw [h,Submodule.mem_bot] at hm
    exact hv.2 hm
  have hx : finrank k (k ∙ v) = 1 := finrank_span_singleton hv.2
  rw [h,finrank_top] at hx
  omega

variable [CharZero k]

theorem five_gap {r : Perm (Fin 5) →* Module.End k V} (hr : Irred r)
    (hd : 1 < finrank k V) : 4 ≤ finrank k V := by
  by_contra! h
  exact hr.on_alternating hd (small_five r (by omega))

theorem six_gap {r : Perm (Fin 6) →* Module.End k V} (hr : Irred r)
    (hd : 1 < finrank k V) : 5 ≤ finrank k V :=
  alt_six_dimension _ (hr.on_alternating hd)

end JM

end Septic.Price
