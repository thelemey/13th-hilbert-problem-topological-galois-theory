import Septic.ParameterField

/-! Записка 44, §9. Перенос алгебраических зависимостей между
разными подполями одного поля и замена образующих. -/
namespace Septic
open IntermediateField Polynomial
open scoped IntermediateField
variable {E F Ω : Type} [Field E] [Field F] [Field Ω] [Algebra E Ω]

theorem transport_algebraic {x : Ω} {K : Type} [Field K] [Algebra F K] (σ : Ω →+* K)
    (h : ∀ a : E, IsAlgebraic F (σ (algebraMap E Ω a))) (hx : IsAlgebraic E x) :
    IsAlgebraic F (σ x) := by
  let L := algebraicClosure F K
  let e : E →+* L := (σ.comp (algebraMap E Ω)).codRestrict L
    (fun a => mem_algebraicClosure_iff.mpr (h a))
  have hu : IsAlgebraic L (σ x) := by
    obtain ⟨p,hp,hz⟩ := hx
    refine ⟨p.map e,Polynomial.map_ne_zero hp,?_⟩
    rw [aeval_def,eval₂_map]
    rw [aeval_def] at hz
    have hh := congrArg σ hz
    rw [hom_eval₂,map_zero] at hh
    exact hh
  exact hu.isIntegral.trans_isAlgebraic F

theorem transport_adjoin {s : Set Ω} {K : Type} [Field K] [Algebra F K] (σ : Ω →+* K)
    (h : ∀ a : E, IsAlgebraic F (σ (algebraMap E Ω a)))
    (hs : ∀ a ∈ s, IsAlgebraic F (σ a)) {x : Ω}
    (hx : IsAlgebraic (adjoin E s) x) : IsAlgebraic F (σ x) := by
  let L := algebraicClosure F K
  let B : IntermediateField E Ω :=
    { (L.toSubfield.comap σ) with algebraMap_mem' := fun a =>
        mem_algebraicClosure_iff.mpr (h a) }
  have hb : adjoin E s ≤ B := IntermediateField.adjoin_le_iff.mpr
    (fun a ha => mem_algebraicClosure_iff.mpr (hs a ha))
  exact transport_algebraic σ (fun a => mem_algebraicClosure_iff.mp (hb a.property)) hx

theorem algebraic_mem_of {x : Ω} {S : IntermediateField E Ω} (hx : x ∈ S) :
    IsAlgebraic S x := isAlgebraic_algebraMap (⟨x,hx⟩ : S)

theorem algebraic_adjoin_of [Algebra F Ω] {s : Set Ω} (h : ∀ a : E, IsAlgebraic F (algebraMap E Ω a))
    (hs : ∀ a ∈ s, IsAlgebraic F a) {x : Ω}
    (hx : IsAlgebraic (adjoin E s) x) : IsAlgebraic F x :=
  transport_adjoin (RingHom.id Ω) h hs hx

end Septic
