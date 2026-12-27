import Septic.CommonRank
import Septic.CommonArrows
import Septic.RankDrop

/-! Записка 44, §7. От решения септики к двум квадратичным стрелкам.
Проверены и перенос общей метки, и точные степени после сокращения. -/
namespace Septic
open Polynomial IntermediateField Module
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

theorem septic_arrows (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (hm : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    SolvableByTower K L →
    ∃ E : IntermediateField k Ω, FullStage L E ∧
      ∃ B : IntermediateField k Ω, FullStage L B ∧ Step E B ∧ AtMostCubic E B ∧
        ∃ (t z : Label → Ω) (P Q R S : B[X]),
          Function.Injective t ∧ crossRank k t = 1 ∧ Function.Injective z ∧
          FractionValues P Q x z ∧ FractionValues R S t z ∧
          (max P.natDegree Q.natDegree = 2 ∧ IsRelPrime P Q) ∧
          (max R.natDegree S.natDegree = 2 ∧ IsRelPrime R S) ∧
          (crossRank k z = 2 ∨ crossRank k z = 3) := by
  intro K L h
  let y := labelIn K x
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx hm
  have hj : Function.Injective y := fun _ _ he => hx.inj (congrArg L.val he)
  obtain ⟨E,s,π,t,hπ,ht,ht',hl⟩ := (tower_iff_rank_one ρ y hρ hj
    (oriented_fg k a b c x) (oriented_trdeg hi hm x)).mp h
  obtain ⟨B,hF,hs,hn,z,P,Q,R,S,hz,hu,hv,hp,hq,hr,hw⟩ :=
    common_arrows ρ y hρ hj s hπ ht ht'
  let j := (stageField L E).val.restrictScalars k
  have he : crossRank k (j ∘ t) = 1 := (crossRank_map j t).trans hl
  have hin := j.injective.comp ht'
  exact ⟨E,s,B,hF,hs,hn,j ∘ t,z,P,Q,R,S,hin,he,hz,hu,hv,
    septic_common_rank hi hx hm hin he.le hz hu hv hp hq hr hw⟩

end Septic
