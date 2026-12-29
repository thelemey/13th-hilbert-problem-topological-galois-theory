import Septic.FrobeniusCover
import Septic.FrobeniusTest

/-! Записка 54. §§2–3. Из одного нарушения (1) в поле одного корня получено накрытие с группой A₇ в поле вычетов. -/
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

omit [IsGalois E M] in
theorem lambda_reduces {r : M} (h : Reduces V r 2) :
    Reduces V ((3 + 2*r)/9) 14 := by
  have hn : (9:Resid V) ≠ 0 := by
    exact_mod_cast (show (↑(9:ℕ) : Resid V) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff _ 17];decide)
  have he : (3 + 2*(2:Resid V))/9 = 14 := by
    apply (div_eq_iff hn).mpr
    linear_combination -7 * seventeen_eq_zero (Resid V)
  rw [← he]
  exact ((Reduces.ofNat V 3).add ((Reduces.ofNat V 2).mul h)).div (Reduces.ofNat V 9) hn

include hx hi hw hn hf hr hl

omit [CharP k 17] in
theorem transfer :
    ∃ (z : Label → Resid V) (t : Resid V), Reduces V w (z i) ∧ Reduces V (algebraMap E M s) t ∧
      (∀ g j, τ g (z j) = z (g • j)) ∧ Function.Injective z ∧
      sevenPolynomial z = poly 14 t ∧ Transcendental k t := by
  obtain ⟨W,hw',_,he,hp⟩ := conjugates π hx hi hw hn hf
  let σ : A7 →* (M ≃+* M) := {
    toFun := fun g => (π g).toRingEquiv
    map_one' := by rw [map_one]; rfl
    map_mul' := fun g u => by rw [map_mul]; rfl }
  obtain ⟨z,t,hz,hs,he',hi',hp',ht⟩ :=
    reduce_at_seventeen (σ:=σ) (τ:=τ) (w:=W) he hr hp hl rfl
  exact ⟨z,t,hw' ▸ hz i,hs,he',hi',hp',ht⟩

set_option maxHeartbeats 650000 in
theorem transfer_cover :
    ∃ (z : Label → Resid V) (t : Resid V), Reduces V w (z i) ∧ Reduces V (algebraMap E M s) t ∧
      (∀ g j, τ g (z j) = z (g • j)) ∧ Function.Injective z ∧
      sevenPolynomial z = poly 14 t ∧ Transcendental k t ∧
      let K := k⟮t⟯
      let Y := labelField K z
      IsGalois K Y ∧ Module.finrank K Y = 2520 ∧
        ∃ ρ : A7 ≃* (Y ≃ₐ[K] Y), ∀ g j, ρ g (labelIn K z j) = labelIn K z (g • j) := by
  obtain ⟨z,t,hz,hs,he,hu,hp,ht⟩ := transfer π hx hi hw hn hf hr hl
  exact ⟨z,t,hz,hs,he,hu,hp,ht,cover he hp hu⟩

end Septic.Frobenius
