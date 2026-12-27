import Septic.DifferentialBasis

/-! Записки 39–41. Координата старшей формы по базису
трансцендентности вычисляется спариванием с частными производными. -/
namespace Septic
open Module
open scoped KaehlerDifferential

variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]
    {n : ℕ} {x : Fin n → M} (hx : IsTranscendenceBasis k x)
    {d : Fin n → Derivation k M M} (hd : ∀ i j, d j (x i) = if i = j then 1 else 0)

noncomputable def formEval (d : Fin n → Derivation k M M) :
    Forms k M n →ₗ[M] M :=
  exteriorPower.alternatingMapToDual M Ω[M⁄k] n
    (fun i => (d i).liftKaehlerDifferential)

omit [CharZero M] in
theorem formEval_wedge (d : Fin n → Derivation k M M) (y : Fin n → M) :
    formEval d (wedge k y) = Matrix.det (Matrix.of fun i j => d j (y i)) := wedge_det d y

include hd in
omit [CharZero M] in
theorem formEval_self : formEval d (wedge k x) = 1 := by
  rw [formEval_wedge]
  have h : Matrix.of (fun i j => d j (x i)) = 1 := by
    ext i j
    rw [Matrix.of_apply,hd,Matrix.one_apply]
  rw [h,Matrix.det_one]

include hx in
theorem top_form_ext {V : Type} [AddCommGroup V] [Module M V]
    {f g : Forms k M n →ₗ[M] V} (he : f (wedge k x) = g (wedge k x)) : f = g := by
  obtain ⟨b,hb⟩ := differential_basis hx
  apply exteriorPower.linearMap_ext
  apply b.ext_alternating
  intro i hi
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
  change f.compAlternatingMap (exteriorPower.ιMulti M n) (b ∘ σ) =
    g.compAlternatingMap (exteriorPower.ιMulti M n) (b ∘ σ)
  rw [AlternatingMap.map_perm,AlternatingMap.map_perm,hb,
    LinearMap.compAlternatingMap_apply,LinearMap.compAlternatingMap_apply]
  exact congrArg (fun z => Equiv.Perm.sign σ • z) he

include hx hd in
theorem top_form_coordinates (w : Forms k M n) : formEval d w • wedge k x = w := by
  have he : (formEval d).smulRight (wedge k x) = LinearMap.id := by
    apply top_form_ext hx
    rw [LinearMap.smulRight_apply,formEval_self hd,one_smul,LinearMap.id_apply]
  exact DFunLike.congr_fun he w

end Septic
