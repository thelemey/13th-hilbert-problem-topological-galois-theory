import Septic.OrbitTransfer

/-! Записка 41. Квантор по инъективным семёркам с заданным
действием в точности равносилен квантору по элементам поля
одного корня вне базы. Для фиксированной метки выбор семёрки
однозначен. -/
namespace Septic
open Polynomial IntermediateField MulAction
open scoped IntermediateField

variable {E M : Type} [Field E] [Field M] [Algebra E M] [IsGalois E M]
    (π : A7 ≃* (M ≃ₐ[E] M)) {x : Label → M} (hπ : PermutesSeven π x)
    (hx : Function.Injective x) (i : Label)

include hπ hx in
theorem label_generator_iff (z : M) :
    z ∈ E⟮x i⟯ ∧ z ∉ (⊥ : IntermediateField E M) ↔
      ∃! y : Label → M, PermutesSeven π y ∧ Function.Injective y ∧ y i = z := by
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  constructor
  · rintro ⟨hz,hn⟩
    rw [← IsGalois.fixedField_fixingSubgroup E⟮x i⟯,fixing_simple,mem_fixedField_iff] at hz
    have hs (g : A7) (hg : g ∈ stabilizer A7 i) : π g z = z :=
      hz (π g) ((mem_stabilizer_iff).mpr ((hπ g i).trans (congrArg x (mem_stabilizer_iff.mp hg))))
    have he : ∃ g, π g z ≠ z := by
      by_contra! h
      apply hn
      apply mem_bot.mpr
      apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
      intro σ
      obtain ⟨g,rfl⟩ := π.surjective σ
      exact h g
    obtain ⟨P,hp,hd,hz'⟩ := polynomial_of_stabilizer π hπ hx i hs he
    let y (j : Label) := aeval (x j) P
    have hy : PermutesSeven π y := by
      intro g j
      unfold y
      rw [← aeval_algHom_apply,hπ g j]
    refine ⟨y,⟨hy,separates (show Realizes E x from fun g => ⟨π g,hπ g⟩) hx hp hd,hz'⟩,?_⟩
    rintro w ⟨hw,_,hw'⟩
    exact orbit_ext π hw hy i (hw'.trans hz'.symm)
  · rintro ⟨y,⟨hy,hi,rfl⟩,_⟩
    refine ⟨?_,orbit_outside π hy hi i⟩
    rw [← IsGalois.fixedField_fixingSubgroup E⟮x i⟯,fixing_simple,mem_fixedField_iff]
    intro σ
    obtain ⟨g,rfl⟩ := π.surjective σ
    intro hg
    exact (hy g i).trans (congrArg y (hx ((hπ g i).symm.trans (mem_stabilizer_iff.mp hg))))

end Septic
