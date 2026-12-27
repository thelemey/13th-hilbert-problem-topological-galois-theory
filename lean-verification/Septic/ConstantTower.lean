import Septic.ConstantDegree

/-! Записка 42, §3. При конечном расширении полей степень расширения
констант делит полную степень. В башне эти степени перемножаются. -/
namespace Septic
open IntermediateField Module
open scoped IntermediateField TensorProduct

section Degree
variable {C E K Ω : Type} [Field C] [Field E] [Field K] [Field Ω]
    [Algebra C E] [Algebra C K] [Algebra C Ω] [Algebra E Ω] [IsScalarTower C E Ω]
    [CharZero C] [FiniteDimensional E Ω]

theorem regular_degree_dvd (hc : algebraicClosure C E = ⊥)
    [Algebra.IsAlgebraic C K] (f : K →ₐ[C] Ω) :
    FiniteDimensional C K ∧ finrank C K ∣ finrank E Ω := by
  let T := tensorEval E f
  letI : FiniteDimensional E (E ⊗[C] K) :=
    FiniteDimensional.of_injective T.toLinearMap (regular_tensor_injective hc f)
  letI : FiniteDimensional C K := finite_of_finrank_pos (by
    rw [← finrank_baseChange (R := E)]
    exact finrank_pos)
  obtain ⟨x,hx⟩ := Field.exists_primitive_element C K
  have ha := Algebra.IsAlgebraic.isAlgebraic (R := C) x
  have hb : IsAlgebraic C (f x) := (ha.isIntegral.map f).isAlgebraic
  have he : finrank E E⟮f x⟯ = finrank C K := by
    rw [adjoin.finrank (hb.tower_top E).isIntegral, regular_degree hc hb,
      minpoly.algHom_eq f f.injective, ← adjoin.finrank ha.isIntegral, hx,
      IntermediateField.finrank_top']
  exact ⟨inferInstance,finrank E⟮f x⟯ Ω,by rw [← he,finrank_mul_finrank]⟩
end Degree

variable {k E F P : Type} [Field k] [Field E] [Field F] [Field P]
    [Algebra k E] [Algebra k F] [Algebra k P] [Algebra E F]
    {δ : Derivation k E E} {η : Derivation k F F} {d : Derivation k P P}

theorem ExtendsDerivation.degree_dvd [CharZero E] [FiniteDimensional E F]
    (h : ExtendsDerivation δ η) :
    FiniteDimensional (constants δ) h.field ∧ finrank (constants δ) h.field ∣ finrank E F := by
  letI := h.algebraic_field
  exact regular_degree_dvd (regular_constants δ) h.field.val

variable [Algebra E P] [Algebra F P] [IsScalarTower E F P]

theorem ExtendsDerivation.trans (h : ExtendsDerivation δ η) (j : ExtendsDerivation η d) :
    ExtendsDerivation δ d := by
  intro x
  rw [IsScalarTower.algebraMap_apply E F P,j _,h _,IsScalarTower.algebraMap_apply E F P]

set_option synthInstance.maxHeartbeats 60000 in
theorem ExtendsDerivation.tower_degree (h : ExtendsDerivation δ η) (j : ExtendsDerivation η d) :
    finrank (constants δ) (h.trans j).field =
      finrank (constants δ) h.field * finrank (constants η) j.field := by
  letI : Algebra h.field (h.trans j).field := inferInstanceAs (Algebra (constants η) j.field)
  letI : Module h.field (h.trans j).field := inferInstanceAs (Module (constants η) j.field)
  letI : IsScalarTower (constants δ) h.field (h.trans j).field := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply (constants δ) F P x
  exact (finrank_mul_finrank (constants δ) h.field (h.trans j).field).symm

end Septic
