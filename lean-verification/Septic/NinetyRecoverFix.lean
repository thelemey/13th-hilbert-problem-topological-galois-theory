import Septic.NinetyRecoverEquation
import Septic.NinetyRecoverIntercept

/-! Записка 52. §8. Восстановление q в произвольном вложении поля сечения в надполе. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {k P Ω : Type} [Field k] [Field P] [Field Ω] [Algebra k P] [Algebra k Ω]
    [Algebra P Ω] [IsScalarTower k P Ω] {K : IntermediateField k Ω}

variable {F T N : Type} [Field F] [Field T] [Field N] [Algebra F Ω] [Algebra F P]
    [Algebra P N] {B : IntermediateField F P} [Algebra B T] [Algebra B N]
    [IsScalarTower B P N] {C : IntermediateField F Ω} {u : Fin 2 → k}

def Recovers (K : IntermediateField k Ω) (q : P) (w : Label → N) : Prop :=
  ∀ (j : N →ₐ[P] Ω) (η : Ω ≃ₐ[K] Ω), (∀ a, η (j (w a)) = j (w a)) →
    η (algebraMap P Ω q) = algebraMap P Ω q

theorem recovers_of_intercept (hc : AlgebraicIndependent C (algebraMap k Ω ∘ u))
    (hC : ∀ (η : Ω ≃ₐ[K] Ω) (a : B), η (algebraMap P Ω a.val) ∈ C)
    (q : B) {r : T} (i : T →ₐ[B] N)
    (e : i r + algebraMap P N (algebraMap k P (u 1)) * algebraMap P N q.val =
      algebraMap P N (algebraMap k P (u 0)))
    {w : Label → T} (gen : adjoin B (Set.range w) = ⊤)
    [Algebra.IsAlgebraic B⟮r⟯ T] : Recovers K q.val (i ∘ w) := by
  intro j η hj
  let p := j.toRingHom.comp i.toRingHom
  let s := η.toAlgHom.toRingHom.comp p
  let b := algebraMap k Ω (u 0)
  let t := algebraMap k Ω (u 1)
  have he : p r + t * algebraMap P Ω q.val = b := by
    have hu := congrArg j e
    rw [map_add,map_mul,j.commutes,j.commutes,j.commutes,
      ← IsScalarTower.algebraMap_apply k P Ω,← IsScalarTower.algebraMap_apply k P Ω] at hu
    exact hu
  have he' : s r + t * η (algebraMap P Ω q.val) = b := by
    have h := congrArg η he
    rw [map_add,map_mul,show η t = t from (η.restrictScalars k).commutes _,
      show η b = b from (η.restrictScalars k).commutes _] at h
    exact h
  have hp (a : B) : p (algebraMap B T a) = algebraMap P Ω a.val := by
    change j (i (algebraMap B T a)) = _
    rw [i.commutes,IsScalarTower.algebraMap_apply B P N,j.commutes]
    rfl
  have hi : AlgebraicIndependent C ![b,t] := by
    rw [show ![b,t] = algebraMap k Ω ∘ u by funext a; fin_cases a <;> rfl]
    exact hc
  symm
  refine recover_equation hi (hC 1 q) (hC η q) p s ?_ ?_ he he' gen ?_
  · intro a
    rw [hp]
    exact hC 1 a
  · intro a
    change η (p (algebraMap B T a)) ∈ C
    rw [hp]
    exact hC η a
  · rintro _ ⟨a,rfl⟩
    exact hj a

end Septic.Ninety
