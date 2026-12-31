import Septic.CurveIndexLinearStep
import Septic.NinetySeptic

/-! Записка 04. §7, лемма 4 для линейной цели размерности ≤ 2 над комплексными числами. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Ninety IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}
variable {I : Type} [Fintype I] [DecidableEq I] {d δ : ℕ}
    {R : A7 →* Matrix I I k} {P : Ideal (MvPolynomial I k)}

theorem septic_linear [Algebra ℚ k] (hk : ℵ₀ ≤ Algebra.trdeg ℚ k)
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) (hd : d ≤ 2)
    (hp : P.IsPrime) (hr : Algebra.trdeg k (MvPolynomial I k ⧸ P) ≤ ↑(d+1))
    (hδ : SectionDegree P d δ) (hb : LinearStable R P) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    ∃ α : A7 ≃* (L ≃ₐ[K] L), PermutesSeven α (labelIn K x) ∧ LinearStep α R P δ := by
  intro K L
  obtain ⟨_,_,α,hα⟩ := septic_group hi hx ht
  have hf := finite_stage_fg L (oriented_fg k a b c x)
  let q (i : Fin 3) : K := ⟨![a,b,c] i,coeff_le_oriented k a b c x
    (subset_adjoin k _ (Set.mem_range_self i))⟩
  have hq : AlgebraicIndependent k q := AlgebraicIndependent.of_comp K.val hi
  let t (i : Fin (d+1)) : Fin 3 := ⟨i.val,by omega⟩
  have hi' : Function.Injective t := fun _ _ h => Fin.ext (congrArg (fun z : Fin 3 => z.val) h)
  exact ⟨α,hα,linear_step α hk hf hp hr hδ hb (hq.comp t hi')⟩

theorem complex_linear {R : A7 →* Matrix I I ℂ} {P : Ideal (MvPolynomial I ℂ)}
    [Algebra ℂ Ω] (hi : AlgebraicIndependent ℂ ![a,b,c])
    (hx : RootLabels a b c x) (ht : Algebra.trdeg ℂ Ω = 3) (hd : d ≤ 2)
    (hp : P.IsPrime) (hr : Algebra.trdeg ℂ (MvPolynomial I ℂ ⧸ P) ≤ ↑(d+1))
    (hδ : SectionDegree P d δ) (hb : LinearStable R P) :
    let K := orientedBase ℂ a b c x
    let L := septicField ℂ a b c x
    ∃ α : A7 ≃* (L ≃ₐ[K] L), PermutesSeven α (labelIn K x) ∧ LinearStep α R P δ :=
  septic_linear enough_complex_constants hi hx ht hd hp hr hδ hb

end Septic.CurveIndex
