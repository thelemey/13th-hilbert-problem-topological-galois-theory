import Septic.FrobeniusCanonical
import Septic.FrobeniusObstruction

/-! Записка 54. §§5–6. Лемма 3 и критерий для одного поля с оператором Картье. -/
namespace Septic.Frobenius
open Polynomial Ninety IntermediateField
open scoped Classical IntermediateField
variable {E M : Type} [Field E] [Field M] [Algebra E M] [IsGalois E M]
    {x : Label → M} {i : Label} {w : M} {l s : E}
    (π : A7 ≃* (M ≃ₐ[E] M)) (hx : PermutesSeven π x) (hi : Function.Injective x)
    (hw : w ∈ E⟮x i⟯) (hn : w ∉ Set.range (algebraMap E M))
    (hf : Ninety.f (algebraMap E M l) w = algebraMap E M s)
variable {V : ValuationSubring M} {k : Type} [Field k] [CharP k 17] [IsAlgClosed k]
    [Algebra k (Resid V)] [CharP (Resid V) 17] {τ : A7 →* (Resid V ≃ₐ[k] Resid V)}
    (hr : ∀ g x u, Reduces V x u → Reduces V (π g x) (τ g u))
    (hl : Reduces V (algebraMap E M l) 14)

section
variable {R : Type} [Field R] [CharP R 17] [Algebra k R]
open KaehlerDifferential Finset
open scoped KaehlerDifferential

structure CartierSystem (h : CurveField k R) (ρ : A7 →* (R ≃ₐ[k] R))
    (W : Label → Label → Ω[R⁄k]) : Prop where
  skew : ∀ i j, W j i = -W i j
  rows : ∀ i, ∑ j ∈ univ.erase i, W i j = 0
  equiv : ∀ g i j, Monodromy.action (ρ g) (W i j) = W (g • i) (g • j)
  regular : ∀ i j, Holomorphic (W i j)
  killed : ∀ i j, Cartier h (W i j) = 0

omit [CharP k 17] in
theorem system_iff (h : CurveField k R) {ρ : A7 →* (R ≃ₐ[k] R)}
    {W : Label → Label → Ω[R⁄k]} : System ρ W ↔ CartierSystem h ρ W := by
  constructor
  · intro hw
    exact ⟨hw.skew,hw.rows,hw.equiv,hw.regular,fun a b =>
      (Cartier.kernel h).mpr (hw.exactForm a b)⟩
  intro hw
  refine ⟨?_,hw.skew,hw.rows,hw.equiv,hw.regular,fun a b =>
    (Cartier.kernel h).mp (hw.killed a b)⟩
  intro i
  have ht : (2:R) ≠ 0 := by
    change (↑(2:ℕ) : R) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff R 17]
    decide
  apply (smul_right_injective _ ht)
  change (2:R) • W i i = (2:R) • (0 : Ω[R⁄k])
  rw [smul_zero,two_smul]
  exact eq_neg_iff_add_eq_zero.mp (hw.skew i i)

omit [CharP k 17] in
theorem vanishes_iff (h : CurveField k R) (ρ : A7 →* (R ≃ₐ[k] R)) :
    Vanishes ρ ↔ ∀ W, CartierSystem h ρ W → W = 0 := by
  simp only [Vanishes,system_iff h]
end

include hx hi hw hn hf hr hl
omit [CharP k 17] in
theorem obstruction_cartier (h : CurveField k (Resid V)) :
    ∃ W, CartierSystem h τ W ∧ ∀ a b, a ≠ b → W a b ≠ 0 := by
  obtain ⟨W,hs,hu⟩ := obstruction π hx hi hw hn hf hr hl h
  exact ⟨W,(system_iff h).mp hs,hu⟩

omit [CharP k 17] hn in
theorem one_field_cartier (h : CurveField k (Resid V))
    (hz : ∀ W, CartierSystem h τ W → W = 0) : w ∈ Set.range (algebraMap E M) :=
  one_field π hx hi hw hf hr hl h ((vanishes_iff h τ).mpr hz)

end Septic.Frobenius
