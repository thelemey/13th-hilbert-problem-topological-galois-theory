import Septic.CurveModel
import Septic.AffineCopies

/-! Записка 39, §§2–5. Критерий для башни с нормальной аффинной
моделью кривой над полем двух параметров и конечной нормализацией. -/
namespace Septic
open IntermediateField Module
open scoped IntermediateField

def SplitModel (C E A : Type) [Field C] [Field E] [Field A] [Algebra C E]
    [Algebra E A] [Algebra C A] [IsScalarTower C E A] : Prop :=
  ∃ R : Subalgebra C E, NormalModel R ∧ AffineConnected C R ∧
    Module.Finite R (integralClosure R A) ∧ IsFractionRing (integralClosure R A) A ∧
    ¬AffineConnected C (integralClosure R A) ∧
    Copies C R (integralClosure R A) (AlgebraicClosure C) 7

def SplitCurve (k E A : Type) [Field k] [Field E] [Field A]
    [Algebra k E] [Algebra E A] : Prop :=
  ∃ C : IntermediateField k E, Algebra.trdeg k C = 2 ∧ SplitModel C E A

section Model
variable {C E M : Type} [Field C] [Field E] [Field M] [Algebra C E]
    [Algebra E M] [Algebra C M] [IsScalarTower C E M] [CharZero C] [CharZero E]
    [IsGalois E M] (ρ : A7 ≃* (M ≃ₐ[E] M))
    (A : IntermediateField E M) (ha : finrank E A = 7)

include ρ ha in
theorem split_model_of_fiber (R : Subalgebra C E) (hr : NormalModel R)
    (hc : GeomConnected C E) (hn : ¬GeomConnected C A) : SplitModel C E A := by
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  obtain ⟨ht,hf,hi⟩ := hr
  letI := Algebra.FiniteType.isNoetherianRing C R
  obtain ⟨hfin,hfrac,_⟩ := finite_normalization R E A
  have hc' := (normal_affine_connected C R E).mpr hc
  have hn' := mt (normalization_connected C R A).mp hn
  exact ⟨R,⟨ht,hf,hi⟩,hc',hfin,hfrac,hn',(affine_seven_copies R ρ A ha hc').mp hn'⟩

end Model

theorem fiber_of_split_model {C E A : Type} [Field C] [Field E] [Field A] [Algebra C E]
    [Algebra E A] [Algebra C A] [IsScalarTower C E A] [CharZero C]
    (h : SplitModel C E A) : GeomConnected C E ∧ ¬GeomConnected C A := by
  obtain ⟨R,⟨_,hf,hi⟩,hc,_,_,hn,_⟩ := h
  exact ⟨(normal_affine_connected C R E).mp hc,mt (normalization_connected C R A).mpr hn⟩

section Stage
variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k E] [Algebra E M]
    [CharZero E] [IsGalois E M] (ρ : A7 ≃* (M ≃ₐ[E] M))
    (A : IntermediateField E M)

include ρ in
theorem fiber_iff_curve (ha : finrank E A = 7) (h : (⊤ : IntermediateField k E).FG)
    (he : Algebra.trdeg k E = 3) : SeparatesFiber k E A ↔ SplitCurve k E A := by
  constructor
  · rintro ⟨C,hd,hc,hn⟩
    obtain ⟨R,hr,_⟩ := surface_curve_model C h he hd
    exact ⟨C,hd,split_model_of_fiber ρ A ha R hr hc hn⟩
  · rintro ⟨C,hd,hs⟩
    exact ⟨C,hd,fiber_of_split_model hs⟩
end Stage

section Global
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω]
    {K : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L] (π : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hπ : ∀ g i, π g (x i) = x (g • i)) (hx : Function.Injective x)
    (hK : Algebra.trdeg k K = 3) (hfg : K.FG)

include hπ hx hK hfg in
theorem tower_iff_curve (i : Label) :
    SolvableByTower K L ↔ ∃ B : IntermediateField k Ω, Tower K B ∧
      B ⊓ L.restrictScalars k = K ∧ SplitCurve k B B⟮stageValue L B (x i)⟯ := by
  rw [tower_iff_fiber π x hπ hx hK i]
  apply exists_congr
  intro B
  apply and_congr_right
  intro ht
  apply and_congr_right
  intro hi
  haveI := stage_galois L ht.le
  obtain ⟨τ,hτ⟩ := stage_action π x hπ ht.le hi
  let y := fun j => stageValue L B (x j)
  have hy : Function.Injective y := by
    intro a b he
    exact hx (Subtype.ext (congrArg (fun z : stageField L B => (z : Ω)) he))
  exact fiber_iff_curve τ _ (degree_seven τ hτ hy i) (top_fg (ht.fg hfg)) (ht.trdeg.trans hK)

end Global
end Septic
