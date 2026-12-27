import Septic.CurvePolynomial
import Septic.OrbitTransfer

/-! Записка 39, §5. Можно заменить тройку парой, если разрешено
менять подготовительный этап. В прямом направлении один и тот же
многочлен подходит для любой пары. -/
namespace Septic
open Polynomial IntermediateField

variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hρ : PermutesSeven ρ x) (hx : Function.Injective x)
    (hf : K.FG) (ht : Algebra.trdeg k K = 3)

include hρ hx hf ht in
theorem all_pairs_of_solution (s : SolvableByTower K L) :
    ∃ E : IntermediateField k Ω, FullStage L E ∧
      ∃ P : Polynomial E, 0 < P.natDegree ∧ P.natDegree < 7 ∧
        ∀ u : Fin 2 → Label, wedge k ((fun i => aeval (x i : Ω) P) ∘ u) = 0 := by
  obtain ⟨E,v,π,hπ,hc⟩ := (tower_iff_curve_field ρ x hρ hx hf ht).mp s
  letI := stage_galois L v.tower.le
  obtain ⟨P,hp,hl,hw⟩ := curve_polynomial π hπ (stage_injective E hx) hc
  refine ⟨E,v,P,hp,hl,fun u => ?_⟩
  let j := (stageField L E).val.restrictScalars k
  let w (i : Fin 2) := aeval (stageValue L E (x (u i))) P
  have he : j ∘ w = (fun i => aeval (x i : Ω) P) ∘ u := by
    funext i
    exact (aeval_algHom_apply (stageField L E).val (stageValue L E (x (u i))) P).symm
  rw [← he,wedge_zero_map]
  exact hw u

include hρ hx hf ht in
theorem tower_iff_pair (u : Triple) :
    SolvableByTower K L ↔ ∃ E : IntermediateField k Ω, FullStage L E ∧
      ∃ P : Polynomial E, 0 < P.natDegree ∧ P.natDegree < 7 ∧
        wedge k (fun i : Fin 2 => aeval (x (u i.castSucc) : Ω) P) = 0 := by
  constructor
  · intro s
    obtain ⟨E,v,P,hp,hl,hw⟩ := all_pairs_of_solution ρ x hρ hx hf ht s
    exact ⟨E,v,P,hp,hl,hw (fun i => u i.castSucc)⟩
  · rintro ⟨E,v,P,hp,hl,hw⟩
    apply (tower_iff_polynomial ρ x hρ hx u).mpr
    refine ⟨E,v.tower,v.inter,P,hp,hl,?_⟩
    intro hi
    exact (wedge_zero_iff_dependent k _).mp hw (hi.comp Fin.castSucc (Fin.castSucc_injective 2))

theorem septic_pair {a b c : Ω} {z : Label → Ω} (hi : AlgebraicIndependent k ![a,b,c])
    (hz : RootLabels a b c z) (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c z
    let L := septicField k a b c z
    SolvableByTower K L ↔ ∃ E : IntermediateField k Ω, FullStage L E ∧
      ∃ P : Polynomial E, 0 < P.natDegree ∧ P.natDegree < 7 ∧
        wedge k (fun i : Fin 2 => aeval (z (Fin.castLE (by decide : 2 ≤ 7) i)) P) = 0 := by
  intro K L
  obtain ⟨_,hg,π,hπ⟩ := septic_group hi hz ht
  have hj : Function.Injective (labelIn K z) := fun _ _ he => hz.inj (congrArg L.val he)
  let u : Triple := Fin.castLEEmb (by decide : 3 ≤ 7)
  exact tower_iff_pair π (labelIn K z) hπ hj (oriented_fg k a b c z) (oriented_trdeg hi ht z) u

end Septic
