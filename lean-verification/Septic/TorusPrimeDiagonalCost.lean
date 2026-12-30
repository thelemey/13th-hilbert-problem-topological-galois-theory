import Septic.TorusPrimeDiagonal
import Septic.TorusPrimeCost

/-! Записка 57. §4. Делимость степени из диагонального действия порядка p и контроля всех сопряжений. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {p : ℕ} (ξ : RootCharacter k p)

theorem prime_diagonal_cost [Fact p.Prime] [Infinite k] [IsAlgClosed k] [FiniteDimensional K Ω] [IsGalois K Ω]
    (he : K ≤ E) (hr : Route E F u) {s : Fin r → Fin n}
    (hi : AlgebraicIndependent k y) (hk : K ≤ generated k y)
    (hl : ∀ τ : Ω ≃ₐ[K] Ω, ∀ i, τ (y (s i)) ∈ F) (hu : PrimeDiagonal ξ K y s) :
    p ^ (r-u.sum) ∣ Descent.extensionDegree K E := by
  letI : Algebra.IsAlgebraic (generated k y) Ω :=
    ⟨fun z => transport_algebraic (RingHom.id Ω)
      (fun a : K => algebraic_mem_of (hk a.property)) (Algebra.IsAlgebraic.isAlgebraic (R:=K) z)⟩
  have hn (i) : y i ≠ 0 := by
    intro he'
    apply hi.transcendental i
    rw [he']
    exact isAlgebraic_zero
  obtain ⟨V,j,hc,hv⟩ := monomial_place hi
  letI : Algebra k (Resid V) := j.toAlgebra
  let I := inertia V (overBase K)
  let σ := (overBase K).comp I.subtype
  have ht : Inertial V σ := inertial_of_all_residues hc (all_residues hc hn hv)
  have hb (b : Columns p r) : ∃ g : I, ∀ i, σ g ((y ∘ s) i) =
      algebraMap k Ω (ξ.val (b i)) * (y ∘ s) i := by
    obtain ⟨g,hg,hb⟩ := prime_lift ξ hc hn hv hk hu b
    exact ⟨⟨g,hg⟩,hb⟩
  let J := scalePairs ξ σ (y ∘ s)
  let f := (MonoidHom.fst I (Shifts p r)).comp J.subtype
  let π := scaleProjection ξ hb
  have ha : Inertial V (σ.comp f) := fun g => ht (f g)
  refine RankMap.galois_cost ξ (constants_unit hc) ha π (AlgHom.id k Ω)
    (I.subtype.comp f) (fun _ _ => rfl) he hr ?_
  intro τ g hg
  funext i
  have hh : σ (f g) (τ (τ.symm (y (s i)))) = τ (τ.symm (y (s i))) := hg _ (hl τ.symm i)
  rw [τ.apply_symm_apply] at hh
  have hu : σ (f g) (y (s i)) = algebraMap k Ω (ξ.val (π.p g i)) * y (s i) :=
    g.property i
  apply (ξ.lift Ω).inj
  apply mul_right_cancel₀ (hn (s i))
  change algebraMap k Ω (ξ.val (π.p g i)) * y (s i) = algebraMap k Ω (ξ.val 0) * y (s i)
  rw [← hu,hh,ξ.zero,map_one,one_mul]

end Septic.Torus
