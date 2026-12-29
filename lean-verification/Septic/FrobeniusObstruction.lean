import Septic.FrobeniusSystem
import Septic.FrobeniusTransfer

/-! Записка 54. §6. Достаточный критерий для одного поля. Ядро Картье выражено точностью дифференциала в поле функций. -/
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

def Vanishes {R : Type} [Field R] [Algebra k R] (τ : A7 →* (R ≃ₐ[k] R)) : Prop :=
  ∀ W, System τ W → W = 0

include hx hi hw hn hf hr hl
omit [CharP k 17] in
theorem obstruction (h : CurveField k (Resid V)) :
    ∃ W, System τ W ∧ ∀ a b, a ≠ b → W a b ≠ 0 := by
  obtain ⟨z,t,_,_,he,hu,hp,_⟩ := transfer π hx hi hw hn hf hr hl
  exact system_exists hu he hp h

omit [CharP k 17] hn in
theorem one_field (h : CurveField k (Resid V)) (hz : Vanishes τ) :
    w ∈ Set.range (algebraMap E M) := by
  by_contra hn
  obtain ⟨W,hs,hu⟩ := obstruction π hx hi hw hn hf hr hl h
  exact hu 0 1 (by decide) (by rw [hz W hs];rfl)

omit hx hi hw hn hf hr hl in
def GoodPlace (π : A7 ≃* (M ≃ₐ[E] M)) (l : E) : Prop :=
  ∃ (V : ValuationSubring M) (k : Type) (_ : Field k) (_ : IsAlgClosed k)
    (_ : Algebra k (Resid V)) (_ : CharP (Resid V) 17)
    (τ : A7 →* (Resid V ≃ₐ[k] Resid V)), CurveField k (Resid V) ∧
    (∀ g x u, Reduces V x u → Reduces V (π g x) (τ g u)) ∧
    Reduces V (algebraMap E M l) 14 ∧ Vanishes τ

omit hn hr hl in
theorem GoodPlace.test (hg : GoodPlace π l) : w ∈ Set.range (algebraMap E M) := by
  obtain ⟨V',k',_,_,_,_,τ',hc,hr',hl',hz⟩ := hg
  exact one_field π hx hi hw hf hr' hl' hc hz

end Septic.Frobenius
