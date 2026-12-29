import Septic.RuledTarget
import Septic.SignCondition
import Septic.SevenTrace

/-! Записка 50. Теорема 1, формула (1) из равенства следа в поле одного корня. Выбор знаков не нужен. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField

theorem scale_square {r : M} (hr : r ≠ 0) (hz : Function.Injective z)
    (he : ∀ i, t i ^ 2 = r*z i) : Function.Injective t ∧ QuadMap t z := by
  constructor
  · intro j l hh
    apply hz
    apply mul_left_cancel₀ hr
    rw [← he,← he,hh]
  exact ⟨1,0,0,0,0,r,by simp [hr],fun i => by simpa using (he i).symm⟩

variable [CharZero k] [IsAlgClosed k] [CharZero M]
    {E : Type} [Field E] [CharZero E] [Algebra k E] [Algebra E M] [IsScalarTower k E M]
    [IsGalois E M] {x : Label → M} (π : A7 ≃* (M ≃ₐ[E] M))

theorem trace_ruled (hp : PermutesSeven π x) (hi : Function.Injective x)
    (ht : Algebra.trdeg k E = 3) {i : Label} (σ : Label ↪ (E⟮x i⟯ →ₐ[E] M))
    (he : slots σ (rootAt E (x i)) = x) {z h : E⟮x i⟯} (hz : z ≠ 0)
    (hj : Function.Injective (slots σ z)) (hr : crossRank k (slots σ z) = 3)
    (hh : h ∈ elementU k E z) (hn : h ≠ 0)
    (hI : 7*(h^2/z)-algebraMap E E⟮x i⟯ (Algebra.trace E E⟮x i⟯ (h^2/z)) = 0) :
    let D := crossField k (slots σ h)
    Algebra.trdeg k D = 1 ∧ (∀ g : A7, ∀ v ∈ D, π g v ∈ D) ∧
      (∀ g : A7, (∀ v ∈ D, π g v = v) → g = 1) ∧ Ruled D (crossField k (slots σ z)) := by
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  have hd := degree_seven π hp hi i
  obtain ⟨a,ha⟩ := (seven_trace_iff hd (h^2/z)).mpr hI
  have h₁ := rank_one_of_element σ hd hz ht hj hr hh hn ⟨a,ha⟩
  have ha' : a ≠ 0 := by
    intro he'
    apply div_ne_zero (pow_ne_zero 2 hn) hz
    rw [← ha,he',map_zero]
  have hs := (map_ne_zero_iff _ (algebraMap E M).injective).mpr ha'
  have hf (l) : slots σ h l ^ 2 = algebraMap E M a * slots σ z l := by
    rw [slots,slots,← map_pow,← (σ l).commutes,← map_mul,ha,div_mul_cancel₀ _ hz]
  obtain ⟨hu,hq⟩ := scale_square hs hj hf
  have hπ := slots_permute π hp σ he h
  exact ⟨h₁,cross_stable π hπ hu,cross_faithful π hπ hu,
    realized_ruled hu hj hq h₁ hr.ge (realizes_constants π hπ)⟩

end Septic.Descent
