import Septic.SpreadModel
import Septic.AffineCriterion

/-! Записка 39, §§2–5. Модель поверхности параметров и конечное
накрытие над ней. По общему слою восстанавливается полевой критерий. -/
namespace Septic
open IntermediateField
open scoped IntermediateField

def SurfaceFamily (k C E A : Type) [Field k] [Field C] [Field E] [Field A]
    [Algebra k C] [Algebra k E] [Algebra C E] [IsScalarTower k C E]
    [Algebra E A] [Algebra C A] [IsScalarTower C E A] : Prop :=
  ∃ (S : Subalgebra k C) (R : Subalgebra C E),
    Algebra.FiniteType k S ∧ IsFractionRing S C ∧ NormalModel R ∧
    AffineConnected C R ∧ ¬AffineConnected C (integralClosure R A) ∧
    Copies C R (integralClosure R A) (AlgebraicClosure C) 7 ∧
    SpreadModel S C R (integralClosure R A) E A

section Model
variable {k C E A : Type} [Field k] [Field C] [Field E] [Field A]
    [Algebra k C] [Algebra k E] [Algebra C E] [IsScalarTower k C E]
    [Algebra E A] [Algebra C A] [IsScalarTower C E A]

theorem family_of_split (h : (⊤ : IntermediateField k C).FG)
    (hs : SplitModel C E A) : SurfaceFamily k C E A := by
  obtain ⟨S,hS,hf⟩ := affine_model h
  obtain ⟨R,⟨ht,hr,hi⟩,hc,hfin,hfrac,hn,hcopies⟩ := hs
  exact ⟨S,R,hS,hf,⟨ht,hr,hi⟩,hc,hn,hcopies,spread_model S C R (integralClosure R A) E A⟩

theorem fiber_of_family [CharZero C] (h : SurfaceFamily k C E A) :
    GeomConnected C E ∧ ¬GeomConnected C A := by
  obtain ⟨_,R,_,_,⟨_,hf,hi⟩,hc,hn,_⟩ := h
  exact ⟨(normal_affine_connected C R E).mp hc,mt (normalization_connected C R A).mpr hn⟩

end Model

def HasSurfaceFamily (k E A : Type) [Field k] [Field E] [Field A]
    [Algebra k E] [Algebra E A] : Prop :=
  ∃ C : IntermediateField k E, Algebra.trdeg k C = 2 ∧ SurfaceFamily k C E A

theorem family_of_curve {k E A : Type} [Field k] [Field E] [Field A]
    [Algebra k E] [Algebra E A] (hf : (⊤ : IntermediateField k E).FG)
    (h : SplitCurve k E A) : HasSurfaceFamily k E A := by
  obtain ⟨C,hd,hc⟩ := h
  exact ⟨C,hd,family_of_split (top_fg (subfield_fg hf C)) hc⟩

theorem fiber_of_surface {k E A : Type} [Field k] [Field E] [Field A]
    [Algebra k E] [Algebra E A] [CharZero E]
    (h : HasSurfaceFamily k E A) : SeparatesFiber k E A := by
  obtain ⟨C,hd,hc⟩ := h
  exact ⟨C,hd,fiber_of_family hc⟩

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω]
    {K : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L] (π : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hπ : ∀ g i, π g (x i) = x (g • i)) (hx : Function.Injective x)
    (hK : Algebra.trdeg k K = 3) (hfg : K.FG)

include hπ hx hK hfg in
theorem tower_iff_surface_family (i : Label) :
    SolvableByTower K L ↔ ∃ B : IntermediateField k Ω, Tower K B ∧
      B ⊓ L.restrictScalars k = K ∧ HasSurfaceFamily k B B⟮stageValue L B (x i)⟯ := by
  constructor
  · intro hs
    obtain ⟨B,ht,hi,h⟩ := (tower_iff_curve π x hπ hx hK hfg i).mp hs
    exact ⟨B,ht,hi,family_of_curve (top_fg (ht.fg hfg)) h⟩
  · rintro ⟨B,ht,hi,h⟩
    exact (tower_iff_fiber π x hπ hx hK i).mpr ⟨B,ht,hi,fiber_of_surface h⟩

end Septic
