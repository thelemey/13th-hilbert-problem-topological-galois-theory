import Septic.HorizontalBasis
import Septic.Jacobian

/-! Записка 42, §2. Система для корня септики в центрированном
степенном базисе. Формула столбцов использует только операции в полях,
след и значения производной на трёх коэффициентах. -/
namespace Septic
open Module IntermediateField

set_option maxHeartbeats 650000

variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k E] [Algebra k M] [Algebra E M]
    [CharZero E] [IsGalois E M] [FiniteDimensional E M]
    {δ : Derivation k E E} {d : Derivation k M M} (hd : ExtendsDerivation δ d)
    (A : IntermediateField E M)

variable [IsScalarTower k E M]

theorem system_of_basis (ha : finrank E A = 7) (v : Basis (Fin 6) E (TraceFree E A)) :
    ∃ w : Fin 6 → TraceFree E A,
      (∀ i, ((w i : A) : M) = d ((v i : A) : M)) ∧
      finrank (constants δ) (LinearMap.ker (system δ (connection v w))) = directionIndex hd A ∧
      (directionIndex hd A = 6 → ∃ U : Basis (Fin 6) E (Fin 6 → E),
        ∀ i, U i ∈ LinearMap.ker (system δ (connection v w))) := by
  obtain ⟨η,hη,hm⟩ := restrict_direction hd A
  obtain ⟨w,hw⟩ := connection_columns hd A hm v
  refine ⟨w,fun i => ?_,system_index hd A hη hm v hw,
    fun hs => independent_solutions hd A hη hm ha hs v hw⟩
  rw [hw]
  exact (hm _).symm

theorem septic_system (ha : finrank E A = 7) {a b c : E} {x : A}
    (hx : x ∉ (⊥ : IntermediateField E A))
    (hf : f (algebraMap E A a) (algebraMap E A b) (algebraMap E A c) x = 0)
    (hs : fx (algebraMap E A a) (algebraMap E A b) (algebraMap E A c) x ≠ 0) :
    let dx := -(x^3 * algebraMap E A (δ a) + x^2 * algebraMap E A (δ b) +
      x * algebraMap E A (δ c)) / fx (algebraMap E A a) (algebraMap E A b) (algebraMap E A c) x
    ∃ (v : Basis (Fin 6) E (TraceFree E A)) (w : Fin 6 → TraceFree E A),
      (∀ i, (v i : A) = x^(i.val+1) - algebraMap E A (average E (x^(i.val+1)))) ∧
      (∀ i, let y := (i.val+1) • (x^i.val * dx)
            (w i : A) = y - algebraMap E A (average E y)) ∧
      finrank (constants δ) (LinearMap.ker (system δ (connection v w))) = directionIndex hd A := by
  intro dx
  obtain ⟨η,hη,hm⟩ := restrict_direction hd A
  obtain ⟨v,hv⟩ := centered_basis E ha hx
  obtain ⟨w,hw⟩ := connection_columns hd A hm v
  have he : η x = dx := by
    rw [implicit_derivative η hf hs,hη _,hη _,hη _]
  refine ⟨v,w,fun i => ?_,fun i => ?_,system_index hd A hη hm v hw⟩
  · rw [hv,average,ha]
    norm_num
  · have hh (t : E) : δ (t / 7) = δ t / 7 := by
      have hc : δ ((7 : E)⁻¹) = 0 := (constants δ).inv_mem
        (by norm_cast; exact (constants δ).natCast_mem 7 : (7 : E) ∈ constants δ)
      rw [div_eq_mul_inv,δ.leibniz,hc,smul_zero,zero_add,smul_eq_mul,mul_comm,div_eq_mul_inv]
    dsimp only
    rw [hw,hv,map_sub,hη _,hh,trace_subfield hd A hm,η.leibniz_pow,
      Nat.add_sub_cancel,he,smul_eq_mul,average,ha]
    norm_num

end Septic
