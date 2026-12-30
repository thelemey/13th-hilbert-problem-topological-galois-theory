import Septic.CurveFreedom
import Septic.ExternalArguments
import Septic.SignJointRanks

/-! Записка 48, §8. Одно поле кривой с точным действием
даёт все три строки таблицы без дальнейшей замены поля. -/

namespace Septic.SignFraction
open SignJet IntermediateField
open scoped IntermediateField

variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k E] [Algebra k M]
    [Algebra E M] [IsScalarTower k E M] {D : IntermediateField k M}
    {p q u : M}

theorem independent_pair (hp : Transcendental D p) (hq : Transcendental D⟮p⟯ q) :
    AlgebraicIndependent D ![p,q] := by
  let r : D⟮p⟯ := ⟨p,mem_adjoin_simple_self D p⟩
  have hr : Transcendental D r := fun ha => hp (ha.algHom D⟮p⟯.val)
  let f : Fin 2 → Fin 1 ⊕ Fin 1 := ![.inr 0,.inl 0]
  have hf : Function.Injective f := by
    intro i j
    exact (by decide : ∀ i j, (![.inr 0,.inl 0] : Fin 2 → Fin 1 ⊕ Fin 1) i =
      (![.inr 0,.inl 0] : Fin 2 → Fin 1 ⊕ Fin 1) j → i = j) i j
  have he : Sum.elim ![q] (algebraMap D⟮p⟯ M ∘ ![r]) ∘ f = ![p,q] := by
    funext j
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j with rfl | rfl <;> rfl
  rw [← he]
  exact ((algebraicIndependent_iff_transcendental.mpr hr).sumElim_comp
    (algebraicIndependent_iff_transcendental.mpr hq)).comp f hf

theorem velocity_mem [CharZero M] (hd : Algebra.trdeg k D = 1)
    (hu : u ∈ D) (d : Derivation k M M) (h : d u = 1)
    {x : M} (hx : x ∈ D) : d x ∈ D := by
  let t (i : Label) := if i = 0 then x else u
  have ht (i) : t i ∈ D := by unfold t; split <;> assumption
  obtain ⟨b,hb,hc⟩ := curve_velocities D hd ht
  obtain ⟨l,hl⟩ := hc d
  have he : l*b 1 = 1 := (show d u = l*b 1 from hl 1).symm.trans h
  have hi : l = (b 1)⁻¹ := eq_inv_of_mul_eq_one_left he
  rw [show d x = l*b 0 from hl 0,hi]
  exact mul_mem (inv_mem (hb 1)) (hb 0)

def Rows (k : Type) [Field k] [Algebra k M] (π : A7 ≃* (M ≃ₐ[E] M)) (r : Cardinal) :=
  ∃ v : Label → M, PermutesSeven π v ∧ Function.Injective v ∧
    PermutesSeven π (fun i => v i ^ 2) ∧ Function.Injective (fun i => v i ^ 2) ∧
    crossRank k v = r ∧ crossRank k (fun i => v i ^ 2) = 3

omit [Algebra k E] [IsScalarTower k E M] in
theorem rows_of_pair (π : A7 ≃* (M ≃ₐ[E] M)) {v : Label → M}
    {r : Cardinal} (hv : PermutesSeven π v) (hp : pair k v r) : Rows k π r := by
  obtain ⟨hi,hj,hv',hz⟩ := hp
  refine ⟨v,hv,hi,?_,hj,hv',hz⟩
  intro g i
  rw [map_pow,hv]

variable [CharZero k] [CharZero E] [CharZero M] [IsAlgClosed k]
    [IsGalois E M] [FiniteDimensional E M]

theorem all_rows (π : A7 ≃* (M ≃ₐ[E] M)) {x : Label → M}
    (hπ : PermutesSeven π x) (hx : Function.Injective x)
    (ht : Algebra.trdeg k D = 1) (hm : Algebra.trdeg k M = 3)
    (hs : ∀ g : A7, ∀ z ∈ D, π g z ∈ D)
    (hf : ∀ g : A7, (∀ z ∈ D, π g z = z) → g = 1) :
    Rows k π 1 ∧ Rows k π 2 ∧ Rows k π 3 := by
  obtain ⟨w,u,d,_,_,_,hu,hn,_,hd,free⟩ :=
    curve_freedom_of_action π hπ hx ht hs hf
  let U : D := ⟨u,hu⟩
  have hU : Transcendental k U := fun ha => hn (ha.algHom D.val)
  let lift := fun t : Label → D => algebraMap D M ∘ t
  let good := fun t b : Label → D =>
    PermutesSeven π (lift t) ∧ Function.Injective (lift t) ∧ crossRank k (lift t) = 1 ∧
    ∀ (δ : Derivation k M M) i, δ (lift t i) = lift b i * δ u
  have hfree (P : MvPolynomial (Fin 7 ⊕ Fin 7) M) (hP : P ≠ 0) :
      ∃ t b, good t b ∧ MvPolynomial.eval (Sum.elim (lift t) (lift b)) P ≠ 0 := by
    obtain ⟨_,v,_,_,hp,hi,hv,hr,he,hc⟩ := free Unit (fun _ => P) (fun _ => hP)
    exact ⟨fun i => ⟨v i,hv i⟩,fun i => ⟨d (v i),velocity_mem ht hu d hd (hv i)⟩,
      ⟨hp,hi,hr,hc⟩,he ()⟩
  obtain ⟨t,b,hg,all⟩ := together hm hU good hfree
    (fun _ _ h => ⟨h.2.1,h.2.2.1,h.2.2.2⟩)
  obtain ⟨p,q,hp,hq⟩ := external_arguments E ht hm
  obtain ⟨s,_,h₁,h₃,h₂⟩ := all _ _ (independent_pair hp hq)
  have he : PermutesSeven π (lift t) := hg.1
  have hv : PermutesSeven π (frac (lift t) (algebraMap E M p) (algebraMap E M q)) := by
    intro g i
    simp only [frac,map_div₀,map_sub,AlgEquiv.commutes,he g i]
  refine ⟨rows_of_pair π hv h₁,rows_of_pair π ?_ h₂,rows_of_pair π ?_ h₃⟩
  · intro g i
    simp only [map_add,map_pow,AlgEquiv.commutes]
    exact congrArg (fun z : M => (z + algebraMap E M p)^2 + algebraMap E M q) (he g i)
  · intro g i
    have hconst : π g (algebraMap k M s) = algebraMap k M s :=
      ((π g).restrictScalars k).commutes s
    simp only [map_add,map_pow,hconst]
    exact congrArg (fun z : M => z^2 + algebraMap k M s) (hv g i)

end Septic.SignFraction
