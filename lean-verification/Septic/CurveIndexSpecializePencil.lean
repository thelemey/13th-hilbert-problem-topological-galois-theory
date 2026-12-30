import Septic.CurveIndexRegularSection
import Septic.CurveIndexWeightedProduct

/-! Записка 04. §7. Получение сечения исходной степени с подъёмами всех чётных перестановок. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Ninety IntermediateField Module
open scoped Classical IntermediateField
variable {k P N : Type} [Field k] [Field P] [Field N] [Algebra k P] [Algebra k N]
    [Algebra P N] [IsScalarTower k P N] {τ : A7 →* (P ≃ₐ[k] P)}
    {j : ℕ} {y : N} {w : Label → N}

structure PencilSection (τ : A7 →* (P ≃ₐ[k] P)) (j : ℕ) (y : N) (w : Label → N) : Prop where
  degree : finrank P N = pencilDegree j
  gen : adjoin P (Set.range w) = ⊤
  inj : Function.Injective w
  shape : j = 1 ∨ j = 2
  equation : sevenPolynomial w = pencil j y
  lifts : ∀ g : A7, ∃ ν : N ≃ₐ[k] N,
    (∀ a, ν (algebraMap P N a) = algebraMap P N (τ g a)) ∧ ∀ a, ν (w a) = w (g • a)

variable {F B T : Type} [Field F] [Field B] [Field T]
    [Algebra F B] [Algebra B T] [Algebra F T] [IsScalarTower F B T]
    [Algebra B P] [Algebra F P] [IsScalarTower F B P]
    [Algebra F k] [IsScalarTower F k P] {u : Fin 2 → k}

theorem specialize_pencil [IsAlgClosed F] [CharZero P] [CharZero T]
    (hu : IsTranscendenceBasis F u) (hb : AlgebraicIndependent B (algebraMap k P ∘ u))
    (hP : adjoin B (Set.range (algebraMap k P)) = ⊤)
    {σ : A7 →* (B ≃ₐ[F] B)} (hs : ∀ g a, τ g (algebraMap B P a) = algebraMap B P (σ g a))
    {q : B} (hq : Transcendental F q) (hq' : ∀ g, σ g q = q)
    (hj : j = 1 ∨ j = 2) {r y : T} {w : Label → T}
    (hw : adjoin B (Set.range w) = ⊤) (hi : Function.Injective w)
    (hy : sevenPolynomial w = pencil j y) (hr : Transcendental B r)
    (hd : finrank B⟮r⟯ T = pencilDegree j)
    (ha : ∀ g : A7, ∃ γ : T ≃ₐ[F] T, γ r = r ∧
       (∀ a, γ (algebraMap B T a) = algebraMap B T (σ g a)) ∧ ∀ a, γ (w a) = w (g • a)) :
    ∃ (N : IntermediateField P (AlgebraicClosure P)) (s : N) (z : Label → N),
      PencilSection τ j s z := by
  let R := B⟮r⟯
  let x : R := ⟨r,mem_adjoin_simple_self B r⟩
  have hx : Transcendental B x :=
    (transcendental_algebraMap_iff (algebraMap R T).injective).mp hr
  letI : IsScalarTower F R T := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply F B T,IsScalarTower.algebraMap_apply F B R,
      IsScalarTower.algebraMap_apply B R T]
  letI : FiniteDimensional R T := finite_of_finrank_pos (by
    change 0 < finrank B⟮r⟯ T
    rw [hd,pencilDegree]; split <;> decide)
  obtain ⟨N,i,hg,hdeg,hlift⟩ := regular_section (T:=T) hu hb hP hx (simple_generates B r) hq
  refine ⟨N,i y,i ∘ w,hdeg.trans hd,labels_generate i hw hg,i.injective.comp hi,hj,
    ordered_image i.toRingHom hy,?_⟩
  intro g
  obtain ⟨γ,hγ,he,hm⟩ := ha g
  obtain ⟨ν,hν,hj⟩ := hlift (τ g) (σ g) γ (hs g) he hγ (hq' g)
  exact ⟨ν,hν,fun a => (hj (w a)).trans (congrArg i (hm a))⟩

end Septic.CurveIndex
