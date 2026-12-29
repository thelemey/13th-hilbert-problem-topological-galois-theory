import Septic.WildEmbedding

/-! Записка 56. §§3, 4. Подъём действия с неподвижным корнем и коммутирование со сдвигами. -/
namespace Septic.Wild
open Finset Module Frobenius
open scoped Classical WithZero
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] {v : Valuation K ℤᵐ⁰} {w : Valuation L ℤᵐ⁰}
open Polynomial IntermediateField
open scoped IntermediateField
variable {b : K} {z : L}
    (hz : z^17-z = algebraMap K L b) (hg : K⟮z⟯ = ⊤)
variable [IsScalarTower k K L] (σ : A7 →* (K ≃ₐ[k] K)) (τ : A7 →* (L ≃ₐ[k] L))

theorem assemble (k : Type) [Field k] [Algebra k L] (j : A7 → L →+* L)
    (hu : ∀ x, j 1 x = x) (hm : ∀ g r x, j (g*r) x = j g (j r x))
    (hc : ∀ g a, j g (algebraMap k L a) = algebraMap k L a) :
    ∃ τ : A7 →* (L ≃ₐ[k] L), ∀ g x, τ g x = j g x := by
  let e (g : A7) : L ≃+* L :=
    { j g with
      invFun := j g⁻¹
      left_inv := fun x => by change j g⁻¹ (j g x) = x;rw [← hm,inv_mul_cancel,hu]
      right_inv := fun x => by change j g (j g⁻¹ x) = x;rw [← hm,mul_inv_cancel,hu] }
  let f (g : A7) := AlgEquiv.ofRingEquiv (f:=e g) (show ∀ a,
    e g (algebraMap k L a) = algebraMap k L a from hc g)
  exact ⟨⟨⟨f,AlgEquiv.ext hu⟩,fun g r => AlgEquiv.ext (hm g r)⟩,fun _ _ => rfl⟩

include hg

theorem lift_action (hm : minpoly K z = stepPoly b) (hb : ∀ g, σ g b = b) :
    ∃ τ : A7 →* (L ≃ₐ[k] L), (∀ g a, τ g (algebraMap K L a) = algebraMap K L (σ g a)) ∧
      ∀ g, τ g z = z := by
  have hz : z^17-z = algebraMap K L b := (step_eval _ _).mp (hm ▸ minpoly.aeval K z)
  choose j hj he using fun g =>
    step_embed hg hm ((algebraMap K L).comp (σ g).toRingEquiv.toRingHom) (y:=z)
      (by change z^17-z = algebraMap K L (σ g b);rw [hb,hz])
  have ht (g a) : j g (algebraMap K L a) = algebraMap K L (σ g a) := hj g a
  have hu : ∀ x, j 1 x = x := by
    refine step_ext hg (u:=j 1) (v:=RingHom.id _) (fun a => ?_) (he 1)
    rw [ht,map_one]
    rfl
  have hmul : ∀ g r x, j (g*r) x = j g (j r x) := by
    intro g r
    refine step_ext hg (u:=j (g*r)) (v:=(j g).comp (j r)) (fun a => ?_) ?_
    · rw [RingHom.comp_apply,ht,ht,ht,map_mul];rfl
    · rw [RingHom.comp_apply,he,he,he]
  have hc (g a) : j g (algebraMap k L a) = algebraMap k L a := by
    rw [IsScalarTower.algebraMap_apply k K L,ht,(σ g).commutes]
  obtain ⟨ρ,hρ⟩ := assemble k j hu hmul hc
  exact ⟨ρ,fun g a => (hρ _ _).trans (ht g a),fun g => (hρ _ _).trans (he g)⟩

include hz in
theorem commute_deck [CharP L 17]
    (ht : ∀ g a, τ g (algebraMap K L a) = algebraMap K L (σ g a)) (hf : ∀ g, τ g z = z)
    (g : A7) (u : L ≃ₐ[K] L) : Commute (τ g) (deck k K L u) := by
  apply AlgEquiv.ext
  apply step_ext hg (u:=(τ g * deck k K L u).toRingEquiv.toRingHom)
    (v:=(deck k K L u * τ g).toRingEquiv.toRingHom)
  · intro a
    change τ g (u (algebraMap K L a)) = u (τ g (algebraMap K L a))
    rw [u.commutes,ht,u.commutes]
  change τ g (u z) = u (τ g z)
  obtain ⟨i,hi⟩ := deck_translation hz u
  rw [hf,← hi,prime_val,map_add,hf,map_natCast]

end Septic.Wild
