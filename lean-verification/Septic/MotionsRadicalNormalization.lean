import Septic.MotionsRadical
import Septic.MotionsInvariantMoments
import Septic.MotionsRescalePolynomial
import Septic.MotionsCriterion

/-! Записка 61. §7. Радикальная нормировка над допустимым полным этапом. От аффинного ранга к обычному. -/
namespace Septic.Motions
open Polynomial IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

variable {E : IntermediateField k Ω} {P : E[X]} {i j : Label}

def NormalizedStep {K : IntermediateField k Ω} (L : IntermediateField K Ω)
    (x : Label → Ω) (P : E[X]) (i j : Label) : Prop :=
  let y := labels x P
  ∃ (n : ℕ) (u : Ω), 2 ≤ n ∧ n < 7 ∧ u ≠ 0 ∧ u^n = moment y n ∧ u^n ∈ E ∧
    (∀ r, 0 < r → r < n → moment y r = 0) ∧
    let B := E⟮u⟯.restrictScalars k
    Step E B ∧ FullStage L B ∧
    ∃ Q : B[X], Q.natDegree = P.natDegree ∧ labels x Q = scaled y u ∧
      rank k (labels x Q) = affRank k y i j ∧
      ∀ l, IsAlgebraic (adjoin k (Set.range (normed y i j))) (labels x Q l)

set_option maxHeartbeats 600000 in
omit [CharZero k] in
theorem radical_normalization (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) (s : FullStage (septicField k a b c x) E)
    (hp : 0 < P.natDegree) (hl : P.natDegree < 7) (hij : i ≠ j) :
    NormalizedStep (septicField k a b c x) x P i j := by
  obtain ⟨hu,ha,_⟩ := on_full_stage hi hx ht s hp hl hij
  obtain ⟨n,hn,hs,hz,hr⟩ := first_moment hu ha
  have hn' : 0 < n := by omega
  obtain ⟨u,he⟩ := IsAlgClosed.exists_pow_nat_eq (moment (labels x P) n) hn'
  have hv : u ≠ 0 := fun hh => hz (by rw [← he,hh,zero_pow hn'.ne'])
  let K := orientedBase k a b c x
  let L := septicField k a b c x
  let y := labelIn K x
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  letI := stage_galois L s.tower.le
  obtain ⟨π,hπ⟩ := stage_action ρ y hρ s.tower.le s.inter
  obtain ⟨⟨a',ha'⟩,hm⟩ := ambient_moments (stageField L E).val π
    (x:=stageValue L E ∘ y) hπ P
  have hb : u^n ∈ E := by
    obtain ⟨b',hb'⟩ := hm n
    rw [he]
    exact (show (b' : Ω) = moment (labels x P) n from hb') ▸ b'.property
  have hav : meanSeven (labels x P) ∈ E :=
    (show (a' : Ω) = meanSeven (labels x P) from ha') ▸ a'.property
  have hd := radical_step hn' hb
  obtain ⟨Q,hQ,hq⟩ := scale_polynomial hd.le x P hav (mem_adjoin_simple_self E u) hv
  refine ⟨n,u,hn,hs,hv,he,hb,hr,hd,radical_full s π hn' hs hb,Q,hQ,hq,?_⟩
  rw [hq]
  exact ⟨scaled_rank k (hu.ne hij.symm) hn' he hv,scale_algebraic k (hu.ne hij.symm) hn' he⟩

omit [CharZero k] in
theorem affine_to_ordinary (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) (hij : i ≠ j) (h : AffineFourFive k a b c x i j) :
    FourFive k a b c x := by
  obtain ⟨E,s,P,hp,hr⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,hb,Q,hQ,_,hq,_⟩ :=
    radical_normalization hi hx ht s (P:=P) (by omega) (by omega) hij
  exact ⟨_,hb,Q,by rw [hQ];exact hp,hq.trans_le hr⟩

end Septic.Motions
