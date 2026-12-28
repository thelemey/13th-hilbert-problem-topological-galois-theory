import Septic.SpeedColumns
import Septic.MovingRanks

/-! Записка 48. Вклад движения критических точек выражается
через 1, T, T⁻¹. При ненулевом определителе сумма W+zW полна. -/
namespace Septic
variable {R S : Type} [CommRing R] [CommRing S] {M : Type} [Field M]
    {t b : Label → M} {p q : M}
variable {k : Type} [Field k] [Algebra k M] {u : M}

theorem time_identity (d : Derivation k M M) (h : p-q ≠ 0) (hp : u-p ≠ 0) (hq : u-q ≠ 0) :
    d u / ((u-p)*(u-q)) =
      (p-q)⁻¹*(d (moving p q u)/moving p q u +
        d p/(p-q)*((moving p q u)⁻¹-1) - d q/(p-q)*(1-moving p q u)) := by
  rw [moving_derivative]
  unfold moving
  field_simp
  ring

theorem time_mem (d : Derivation k M M) (h : p-q ≠ 0)
    (hp : ∀ i, t i-p ≠ 0) (hq : ∀ i, t i-q ≠ 0)
    (hv : moving p q ∘ t ∈ logSpan k (moving p q ∘ t))
    (hi : (fun i => (moving p q (t i))⁻¹) ∈ logSpan k (moving p q ∘ t)) :
    timeColumn t (d ∘ t) p q ∈ logSpan k (moving p q ∘ t) := by
  let T := moving p q ∘ t
  let W := logSpan k T
  have ho : (1 : Label → M) ∈ W := logSpan_one k _
  have hl : logSpeed k T d ∈ W := Submodule.mem_sup_left ⟨d,rfl⟩
  have hh := W.smul_mem (p-q)⁻¹ (W.sub_mem (W.add_mem hl
    (W.smul_mem (d p/(p-q)) (W.sub_mem hi ho))) (W.smul_mem (d q/(p-q)) (W.sub_mem ho hv)))
  change _ ∈ W
  convert hh using 1
  funext i
  exact time_identity d h (hp i) (hq i)

theorem speed_sum [CharZero M] (ht : Algebra.trdeg k M = 3)
    (d : Derivation k M M) (h : p-q ≠ 0) (hp : ∀ i, t i-p ≠ 0) (hq : ∀ i, t i-q ≠ 0)
    (hr : crossRank k t = 1) (hi : Function.Injective (fun i => moving p q (t i)^2))
    (hr3 : crossRank k (fun i => moving p q (t i)^2) = 3)
    (hd : (speedBlock t (d ∘ t) p q).det ≠ 0) :
    let z := fun i => moving p q (t i)^2
    logSpan k z ⊔ timesSpan z (logSpan k z) = ⊤ := by
  intro z
  let T := moving p q ∘ t
  have hn (i) : z i ≠ 0 := pow_ne_zero _ (div_ne_zero (hp i) (hq i))
  have he (i) : T i^2 = 1*z i := (one_mul _).symm
  have hw := (log_test ht hi hn hr3 one_ne_zero he).mp ((moving_rank k h hq).trans hr)
  have he' : logSpan k z = logSpan k T := logSpan_square k T
  rw [he'] at hw ⊢
  exact speed_columns hp hq (logSpan_one _ _) hw.1 hw.2 (time_mem d h hp hq hw.1 hw.2) hd

end Septic
