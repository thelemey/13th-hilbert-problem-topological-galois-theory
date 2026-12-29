import Septic.NinetyTransport
import Septic.NinetyDescent

/-! Записка 52. Условие на три элемента группы A₇, достаточное для существования сечения. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {m n e : ℤ} {π : M} {ι : Type} [Fintype ι]
open Matrix
variable [DecidableEq ι] {A : Matrix ι ι M} {C : Matrix ι ι k} {r : ι → ℤ}
variable {V : Submodule k⟮s⟯ (ι → M)} {u : ι → M}
variable (ρ : (M ≃ₐ[k⟮s⟯] M) →* Matrix ι ι k)
variable {p : A7} {j : ι → ℕ} {d : ℕ} {t : k} {R : A7 →* Matrix ι ι k}

def cost (e c : ℤ) (j : ι → ℕ) : ℤ :=
  ∑ i, (c - (j i : ℤ)) % e

def HasCost (R : A7 →* Matrix ι ι k) (p : A7) (t : k) (e c a : ℤ) : Prop :=
  ∃ j : ι → ℕ, SpectrumAt (R p) t j ∧ cost e c j = a

def Realizes (k : Type) [Field k] (ι : Type) [Fintype ι] [DecidableEq ι]
    (a₂ a₄ a₇ : ℤ) : Prop :=
  ∀ (p q r : A7) (x y z : k), orderOf p = 2 → orderOf q = 4 → orderOf r = 7 →
    IsPrimitiveRoot x 2 → IsPrimitiveRoot y 4 → IsPrimitiveRoot z 7 →
    ∃ R : A7 →* Matrix ι ι k,
      HasCost R p x 2 1 a₂ ∧ HasCost R q y 4 1 a₄ ∧ HasCost R r z 7 2 a₇

variable [CharZero k] [CharZero M] [IsAlgClosed k]
    (m₀ : Model l s z) (φ : A7 ≃* (M ≃ₐ[k⟮s⟯] M))

include m₀ in
theorem spectral_point (w : Place k M) (he : Nat.card (inertia k⟮s⟯ w) = d) :
    ∃ (p : A7) (t : k), orderOf p = d ∧ IsPrimitiveRoot t d ∧
      ∀ (R : A7 →* Matrix ι ι k) (c a : ℤ), HasCost R p t d c a →
      ∃ P : WeightChart w (descended (R.comp φ.symm.toMonoidHom)) d, P.length c = a := by
  have h := m₀.properties.1
  haveI := finite_parameter h.fg h.trdeg m₀.trans
  obtain ⟨g,hg⟩ := generator (D:=k⟮s⟯) (w:=w) h
  obtain ⟨χ,hi,hχ⟩ := tame h k⟮s⟯ w
  have hd := hg.trans he
  refine ⟨φ.symm g.val,χ g,?_,?_,?_⟩
  · rw [MulEquiv.orderOf_eq,Subgroup.orderOf_coe,hd]
  · rw [IsPrimitiveRoot.iff_orderOf,orderOf_injective χ hi,hd]
  rintro R c a ⟨j,hj,hc⟩
  have hp : (0 : ℤ) < (d : ℤ) := by
    exact_mod_cast he ▸ Nat.card_pos (α:=inertia k⟮s⟯ w)
  obtain ⟨P,hP⟩ := spectrum_chart (R.comp φ.symm.toMonoidHom) hi g hχ
    (congrArg Nat.cast hd) hp (j:=j) hj
  exact ⟨P,by rw [WeightChart.length,hP]; exact hc⟩

end Septic.Ninety
