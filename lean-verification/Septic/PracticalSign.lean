import Septic.SignColumns
import Septic.OverlapMatrix
import Septic.SignCondition

/-! Записка 48, §4. Практическая проверка при выполнении
условий на ранг и полноту суммы. Можно взять степенной базис
из seven_coordinates. -/
namespace Septic
open Module
variable {k E A M : Type} [Field k] [Field E] [Field A] [Field M]
    [Algebra k E] [Algebra E A] [Algebra k A] [IsScalarTower k E A]
    [Algebra k M] [Algebra E M] [IsScalarTower k E M] [Algebra.IsAlgebraic E M]
    [CharZero E] [CharZero A] [CharZero M] [FiniteDimensional E A]

theorem practical_sign_test (σ : Label ↪ (A →ₐ[E] M))
    (hd : finrank E A = 7) (ht : Algebra.trdeg k E = 3)
    {z : A} (hz : z ≠ 0) (hi : Function.Injective (slots σ z))
    (hr : crossRank k (slots σ z) = 3) (hw : elementW k E z ⊔ timesSpan z (elementW k E z) = ⊤)
    {u : Fin 3 → E} (hu : IsTranscendenceBasis k u)
    {d : Fin 3 → Derivation k E E} (he : ∀ i l, d l (u i) = if i = l then 1 else 0)
    (j : A ≃ₗ[E] (Fin 7 → E)) (hj : ∀ l : Fin 7, j 1 l = if 0 = l then 1 else 0) :
    let B := overlapMatrix j (signColumns d z) z
    let h := overlapGenerator j (signColumns d z) z
    let y := h^2/z
    LinearMap.ker B.mulVecLin = Submodule.span E {maximalVector B} ∧
      h ∈ elementU k E z ∧ h ≠ 0 ∧
      (SignCondition k σ z ↔ 7*y-algebraMap E A (Algebra.trace E A y) = 0) ∧
      (SignCondition k σ z ↔ ∀ i : Fin 6, j y i.succ = 0) := by
  intro B h y
  obtain ⟨hf,hl⟩ := element_dimensions σ hd hz ht hi hr
  have hb := signColumns_range hu he z
  obtain ⟨hk,hh,hn⟩ := overlap_generator j (signColumns d z) z hz
    (by rw [hb,hf]) (by rw [hb,hw])
  rw [hb] at hh
  have hh' : h ∈ elementU k E z := hh
  have hs : SignCondition k σ z ↔ ∃ a : E, algebraMap E A a = y := by
    refine ⟨fun hs => hs.2.2.2.2 h hh' hn,?_⟩
    rintro ⟨a,ha⟩
    refine ⟨hz,hi,hr,hw,fun w hm _ => ?_⟩
    obtain ⟨c,rfl⟩ := line_multiple (hl.mpr hw) hh' hn hm
    refine ⟨c^2*a,?_⟩
    rw [map_mul,map_pow,ha,Algebra.smul_def,mul_pow,mul_div_assoc]
  exact ⟨hk,hh',hn,hs.trans (seven_trace_iff hd y),hs.trans (six_vanishing_coefficients j hj y)⟩

end Septic
