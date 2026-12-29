import Septic.AxisConjugation
import Septic.TorsionDetects

/-! Записка 49, §7. Совместимость с кручением заставляет
полулинейный перенос коммутировать с каждым естественным
эндоморфизмом. Вычислять всё кольцо эндоморфизмов не требуется. -/
namespace Septic.Deformation
open Quarter WeierstrassCurve Affine IntermediateField Cubic Twist
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M]
    [CharZero F] [CharZero M] {p : F}

theorem TwoPrimary.map {A B : Type*} [AddCommGroup A] [AddCommGroup B] {P : A}
    (h : TwoPrimary P) (f : A →+ B) : TwoPrimary (f P) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,by rw [← map_nsmul,hn,map_zero]⟩

theorem Natural.centralizes (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hp : p ≠ 0) (hp' : p ≠ 1728)
    {f : Points (model p) M →+ Points (model p) M} (h : Natural f)
    (σ : M ≃+* M) (hσ : ∀ x : F, ∃ y : F, σ (algebraMap F M x) = algebraMap F M y)
    (e : Points (model p) M ≃+ Points (model p) M)
    (he : ∀ P, axis (e P) = (axis P).map σ)
    (ht : ∀ P, TwoPrimary P → e P = P) (P : Points (model p) M) :
    e (f P) = f (e P) := by
  have hh := (h.conjugate σ hσ e he).torsion_ext hd hf hp hp' h (fun Q hQ => by
    change e (f (e.symm Q)) = f Q
    have hu : e.symm Q = Q := e.symm_apply_eq.mpr (ht Q hQ).symm
    rw [hu,ht _ (hQ.map f)])
  have hu : e (f (e.symm (e P))) = f (e P) := DFunLike.congr_fun hh (e P)
  rwa [e.symm_apply_apply] at hu

omit [CharZero F] in
theorem Natural.moves (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    {f : Points (model p) M →+ Points (model p) M} (h : Natural f)
    {P : Points (model p) M} (hp : Moves F P) (hn : f ≠ 0) : Moves F (f P) := by
  have hm (W : WeierstrassCurve M) {u : M} (hu : IsAlgebraic F u)
      (hw : W = short u) (R : W.toAffine.Point) (hr : Moves F R) : Moves F (R+R) := by
    subst W
    exact double_moves hu R hr
  have hu : IsAlgebraic F (algebraMap F M p/(1728-algebraMap F M p)) :=
    by simpa only [map_div₀,map_sub,map_ofNat] using
      (isAlgebraic_algebraMap (A := M) (p/(1728-p)))
  exact Classical.byContradiction fun he => hn (h.kill hd hf hp
    (hm _ hu (base_model (M := M) p) _ hp) he)

end Septic.Deformation
