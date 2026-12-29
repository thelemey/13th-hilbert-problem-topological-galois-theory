import Septic.NaturalPointMaps

/-! Записка 49, §7. Совпадение абсцисс двух гомоморфизмов
даёт один общий знак. Он сокращается при сопряжении. -/
namespace Septic.Deformation
open Quarter WeierstrassCurve Affine
open scoped Classical
section
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem uniform_sign (f g : A →+ B) (h : ∀ P, f P = g P ∨ f P = -g P) :
    (∀ P, f P = g P) ∨ ∀ P, f P = -g P := by
  by_contra! hn
  obtain ⟨⟨P,hP⟩,⟨Q,hQ⟩⟩ := hn
  have he := (h P).resolve_left hP
  have hf := (h Q).resolve_right hQ
  rcases h (P+Q) with ha|ha
  · rw [map_add,map_add,hf,add_left_inj] at ha
    exact hP ha
  · rw [map_add,map_add,he,neg_add,add_right_inj] at ha
    exact hQ ha

theorem commute_sign (a b : A →+ A) (e : A ≃+ A) (f : A →+ A)
    (h : ∀ P, a (e P) = e (b P) ∨ a (e P) = -e (b P))
    (hf : ∀ P, f (b P) = b (f P)) :
    ∀ P, e (f (e.symm (a P))) = a (e (f (e.symm P))) := by
  intro P
  obtain ⟨Q,rfl⟩ := e.surjective P
  rcases uniform_sign (a.comp e.toAddMonoidHom) (e.toAddMonoidHom.comp b) h with he|he
  · change ∀ P, a (e P) = e (b P) at he
    rw [he,e.symm_apply_apply,e.symm_apply_apply,he,hf]
  · change ∀ P, a (e P) = -e (b P) at he
    rw [he,map_neg,e.symm_apply_apply,e.symm_apply_apply,he,map_neg,map_neg,hf]

end

variable {F M : Type} [Field F] [Field M] [Algebra F M] {W : WeierstrassCurve F}

theorem axis_map (σ : M →ₐ[F] M) (P : Points W M) :
    axis (Point.map σ P) = (axis P).map σ := by cases P <;> rfl

theorem Natural.conjugate {f : Points W M →+ Points W M} (h : Natural f)
    (σ : M ≃+* M) (hσ : ∀ x : F, ∃ y : F, σ (algebraMap F M x) = algebraMap F M y)
    (e : Points W M ≃+ Points W M) (he : ∀ P, axis (e P) = (axis P).map σ) :
    Natural (e.toAddMonoidHom.comp (f.comp e.symm.toAddMonoidHom)) := by
  intro τ P
  let μ : M →ₐ[F] M :=
    ⟨σ.symm.toRingHom.comp (τ.toRingHom.comp σ.toRingHom),fun x => by
      change σ.symm (τ (σ (algebraMap F M x))) = algebraMap F M x
      apply σ.injective
      rw [σ.apply_symm_apply]
      obtain ⟨y,hy⟩ := hσ x
      rw [hy,τ.commutes]⟩
  apply commute_sign (Point.map τ) (Point.map μ) e f _ (h μ) P
  intro Q
  apply (axis_fiber _ _).mp
  rw [axis_map,he,he,axis_map]
  cases axis Q with
  | none => rfl
  | some x =>
    change some (τ (σ x)) = some (σ (σ.symm (τ (σ x))))
    rw [σ.apply_symm_apply]

end Septic.Deformation
