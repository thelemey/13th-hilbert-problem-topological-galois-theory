import Septic.CommonOrbit
import Septic.OrbitArrow
import Septic.TwoSquareRoots

/-! Записка 41, теорема 6. Обратная импликация и специализация
к исходной септике с тремя независимыми коэффициентами. -/
namespace Septic
open IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω] [IsAlgClosed Ω]
    {K E : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hρ : PermutesSeven ρ x) (hx : Function.Injective x)

omit [CharZero Ω] [IsAlgClosed Ω] in
theorem compare_arrows {M : IntermediateField E Ω}
    {π : A7 ≃* (M ≃ₐ[E] M)} {u v : Label → M} {z : Ω}
    (hu : PermutesSeven π u) (hi : Function.Injective u)
    (hv : PermutesSeven π v) (hj : Function.Injective v)
    (hs : ∀ w, PermutesSeven π w → Function.Injective w →
      (theta k w = 0 ↔ theta k (fun j => w j ^ 2) = 0))
    (h₁ : OneSquare E (u 0 : Ω) z) (h₂ : OneSquare E (v 0 : Ω) z) :
    theta k u = 0 ↔ theta k v = 0 := by
  obtain ⟨a,ha,_,ha₀,hθ⟩ := one_square_orbit hu hi hs h₁
  obtain ⟨b,hb,_,hb₀,hθ'⟩ := one_square_orbit hv hj hs h₂
  have hab := orbit_ext π ha hb 0 (Subtype.ext (ha₀.trans hb₀.symm))
  rw [hab] at hθ
  exact hθ.symm.trans hθ'

omit [CharZero Ω] [IsAlgClosed Ω] [IsGalois K L] in
theorem compare_at_stage {π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)}
    (hs : PreservesSquare L x) (s : FullStage L E)
    (hπ : PermutesSeven π (stageValue L E ∘ x)) (hxi : Function.Injective x)
    {v : Label → stageField L E} (hv : PermutesSeven π v) (hi : Function.Injective v)
    {z : Ω} (h₁ : (x 0 : Ω) ∉ E → OneSquare E (x 0 : Ω) z)
    (h₂ : (v 0 : Ω) ∉ E → OneSquare E (v 0 : Ω) z) :
    theta k (stageValue L E ∘ x) = 0 ↔ theta k v = 0 := by
  have hj := stage_injective E hxi
  have hp := h₁ (orbit_outside_stage hπ hj)
  have hq := h₂ (orbit_outside_stage hv hi)
  exact compare_arrows hπ hj hv hi (fun u => hs E s.tower s.inter π u hπ) hp hq

include hρ hx in
theorem join_stage (s : FullStage L E)
    {π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)}
    (hπ : PermutesSeven π (stageValue L E ∘ x)) {y : Label → stageField L E}
    (hy : PermutesSeven π y) (hi : Function.Injective y) :
    ∃ B : IntermediateField k Ω, E ≤ B ∧ FullStage L B ∧ ∃ z : Ω,
      ((x 0 : Ω) ∉ B → OneSquare B (x 0 : Ω) z) ∧
      ((y 0 : Ω) ∉ B → OneSquare B (y 0 : Ω) z) := by
  obtain ⟨F,hef,sf,z,hu,hv⟩ := common_orbit hπ (stage_injective E hx) hy hi s
  obtain ⟨B,hfb,sb,h₁,h₂⟩ := both_normal ρ hρ sf hu hv
  exact ⟨B,hef.trans hfb,sb,z,h₁,h₂⟩

include hρ hx in
theorem square_forces_root (hs : PreservesSquare L x) (s : FullStage L E)
    (h : ThetaAt L E x) :
    ∃ B : IntermediateField k Ω, FullStage L B ∧ theta k (stageValue L B ∘ x) = 0 := by
  obtain ⟨π,y,hπ,hy,hi,hz⟩ := h
  haveI := stage_galois L s.tower.le
  obtain ⟨B,le,sb,z,h₁,h₂⟩ := join_stage ρ x hρ hx s hπ hy hi
  obtain ⟨τ,hτ⟩ := stage_action ρ x hρ sb.tower.le sb.inter
  have hτ' : PermutesSeven τ (stageValue L B ∘ x) := hτ
  obtain ⟨v,hv,hj,he,ht⟩ := transfer_orbit hπ hx le hτ' hy hi
  rw [← he 0] at h₂
  have heq := compare_at_stage x hs sb hτ' hx hv hj h₁ h₂
  exact ⟨B,sb,heq.mpr (ht.mpr hz)⟩

include hρ hx in
theorem square_criterion
    (hn : ∀ B : IntermediateField k Ω, FullStage L B → theta k (stageValue L B ∘ x) ≠ 0) :
    ¬SolvableByTower K L ↔ PreservesSquare L x := by
  refine ⟨no_solution_square ρ x hρ hx,?_⟩
  intro hs h
  obtain ⟨B,t,hb,hθ⟩ := (tower_iff_theta ρ x hρ hx).mp h
  obtain ⟨F,sf,hf⟩ := square_forces_root ρ x hρ hx hs ⟨t,hb⟩ hθ
  exact hn F sf hf

theorem septic_square_criterion [CharZero k] {a b c : Ω} {y : Label → Ω}
    (h : AlgebraicIndependent k ![a,b,c]) (hy : RootLabels a b c y)
    (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c y
    let L := septicField k a b c y
    ¬SolvableByTower K L ↔ PreservesSquare L (labelIn K y) := by
  intro K L
  obtain ⟨_,hg,π,hπ⟩ := septic_group h hy ht
  have hi : Function.Injective (labelIn K y) := fun _ _ he => hy.inj (congrArg L.val he)
  exact square_criterion π (labelIn K y) hπ hi (fun B _ => stage_theta_ne h hy ht B)

end Septic
