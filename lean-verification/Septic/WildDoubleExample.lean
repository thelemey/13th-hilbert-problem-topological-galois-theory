import Septic.WildDoubleOrder
import Septic.FrobeniusLine

/-! Записка 56. §6. Глобальный контрпример к спуску голоморфности точных форм без условия на дифференту. -/
namespace Septic.Wild
open Finset Module Frobenius KaehlerDifferential
open scoped Classical KaehlerDifferential WithZero
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] [IsAlgClosed k]
    [CharP K 17] [CharP L 17]
    (h : CurveField k K)
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
variable {v : Valuation K ℤᵐ⁰} {w : Valuation L ℤᵐ⁰}
    {d : Derivation k K K} {δ : Derivation k L L} {ω : Ω[K⁄k]}
open scoped IntermediateField
variable {t : K} {z : L} (ht : SimplePoles k t)
    (hz : z^17-z = algebraMap K L (t^2)) (hg : K⟮z⟯ = ⊤)

def Failure (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] (t : K) : Prop :=
  let ω := D k L (algebraMap K L t)
  let p := Monodromy.push (inclusion k K L)
  Exact (D k K t) ∧ ¬ Holomorphic (D k K t) ∧ p (D k K t) = ω ∧
  ω ≠ 0 ∧ Exact ω ∧ Holomorphic ω ∧ (∀ g, Monodromy.action (deck k K L g) ω = ω) ∧
  (∀ η, p η = ω → ¬ Holomorphic η) ∧ ¬ SmallDifferent k K L

include h ht hz hg in
theorem double_example :
    CurveField k L ∧ IsGalois K L ∧ finrank K L = 17 ∧ Failure k K L t := by
  obtain ⟨hf,ha⟩ := step_galois hz hg
  have H := upstairs (L:=L) h
  obtain ⟨v,hv,hp⟩ := ht.exists_pole
  have hn : t ≠ 0 := by rintro rfl;simp at hp
  have hb : placeOrder v (t^2) = -2 := by rw [order_square v hn,ht.simple v hv hp];decide
  obtain ⟨he,hne,hnr⟩ := nonregular h ht
  have hr := double_regular h H ht hz hg
  have hi := push_injective h H
  have hd := pull_dt k K L t
  refine ⟨H,ha,step_degree_exact h hv (Or.inr hb) hz hg,
    he,hnr,hd,?_,⟨_,rfl⟩,hr,?_,?_,?_⟩
  · rw [← hd]
    exact (map_ne_zero_iff _ hi).mpr hne
  · intro g
    change Monodromy.push (deck k K L g).toAlgHom (D k L (inclusion k K L t)) = _
    rw [← one_smul L (D k L (inclusion k K L t)),Monodromy.push_pure,
      map_one,one_smul,AlgEquiv.coe_algHom,deck_fixes]
    rfl
  · intro η hη
    rw [hi (hη.trans hd.symm)]
    exact hnr
  · intro hs
    exact hnr (descend_regular h H hs (by rw [hd];exact hr) he)

omit [Algebra k L] [Algebra K L] [IsScalarTower k K L] [CharP L 17] in
include h in
theorem simple_line (hu : Transcendental k t) (hd : finrank k⟮t⟯ K = 1) :
    SimplePoles k t := by
  refine ⟨pole_exists h hu,fun v hv hp => ?_⟩
  have hh := single_uniformizer h (inverse_transcendental hu) (by rw [inverse_parameter,hd])
    hv (by rw [v.map_inv];exact inv_lt_one_of_one_lt₀ hp)
  have := hh.2
  rw [inv_order] at this
  omega

end Septic.Wild
