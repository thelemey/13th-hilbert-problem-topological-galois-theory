import Septic.HasseDividedDifference
import Septic.HasseJacobianTest

/-! Записка 55. §6. Две линейные связи для уравнения P = λQ на слое рациональной функции. -/
namespace Septic.HasseWitt
open MvPolynomial IntermediateField
open scoped IntermediateField
variable {R A Ω : Type} [CommRing R] [Field A] [Field Ω] [Algebra A Ω]
    {V : ValuationSubring Ω} {f : R →+* A} {g : R →+* Resid V}
    (hf : ∀ i, Reduces V (algebraMap A Ω (f i)) (g i))
    {a l : A} {b c : Ω} {t u v s : Resid V}
    (ha : Reduces V (algebraMap A Ω a) t) (hb : Reduces V b u) (hc : Reduces V c v)
    (hl : Reduces V (algebraMap A Ω l) s)

noncomputable def rowEntry {S : Type} [CommRing S] (g : R →+* S)
    (t u v s : S) (P Q : Tri R) (i : Fin 3) : S :=
  atThree g t u v (pderiv i P) - s * atThree g t u v (pderiv i Q)

def Equation (f : R →+* A) (a l : A) (b c : Ω) (P Q : Tri R) : Prop :=
  let e := atThree ((algebraMap A Ω).comp f) (algebraMap A Ω a) b c
  e P = algebraMap A Ω l * e Q

variable {P Q : Tri R} (h : Equation f a l b c P Q)
include h

theorem Equation.conjugate {L : IntermediateField A Ω} (σ : L →ₐ[A] Ω)
    (X Y : L) (hX : X.val = b) (hY : Y.val = c) : Equation f a l (σ X) (σ Y) P Q := by
  let e := atThree ((algebraMap A L).comp f) (algebraMap A L a) X Y
  have he (τ : L →ₐ[A] Ω) (p : Tri R) :
      τ (e p) = atThree ((algebraMap A Ω).comp f) (algebraMap A Ω a) (τ X) (τ Y) p := by
    have hh : τ.toRingHom.comp ((algebraMap A L).comp f) = (algebraMap A Ω).comp f :=
      RingHom.ext fun r => τ.commutes (f r)
    exact (map_three _ τ.toRingHom _ _ _ p).trans (by rw [hh,show τ.toRingHom
      (algebraMap A L a) = algebraMap A Ω a from τ.commutes a];rfl)
  have hh : e P = algebraMap A L l * e Q := by
    apply L.val.injective
    change L.val (e P) = L.val _
    rw [map_mul,he,he,L.val.commutes,show L.val X = b from hX,show L.val Y = c from hY]
    exact h
  unfold Equation
  dsimp only
  rw [← he,← he,hh,map_mul,σ.commutes]

include hf ha hb hc hl in
theorem Equation.row :
    JacobianRow A V b c u v (rowEntry g t u v s P Q 1) (rowEntry g t u v s P Q 2) := by
  let j := (algebraMap A Ω).comp f
  let e := atThree j (algebraMap A Ω a) b c
  have hr (U : Tri R) := reduce_three (f:=j) hf ha hb hc U
  change e P = algebraMap A Ω l * e Q at h
  constructor
  · intro D
    refine ⟨_,_,(hr (pderiv 1 P)).sub (hl.mul (hr (pderiv 1 Q))),
      (hr (pderiv 2 P)).sub (hl.mul (hr (pderiv 2 Q))),?_⟩
    have hd (p : Tri R) : D (e p) = e (pderiv 1 p)*D b + e (pderiv 2 p)*D c :=
      derive_three D (f:=j) (fun r => D.map_algebraMap (f r)) (D.map_algebraMap a) _ _ _
    have ht := congrArg D h
    rw [hd,D.leibniz,hd,D.map_algebraMap,smul_zero,add_zero,smul_eq_mul] at ht
    linear_combination ht
  intro σ X Y hX hY hx hy
  have he := Equation.conjugate (f:=f) (a:=a) (l:=l) (P:=P) (Q:=Q) h σ X Y hX hY
  obtain ⟨d,k,hd,hk,hp⟩ := divided (f:=j) hf ha hb hc hx hy P
  obtain ⟨d',k',hd',hk',hq⟩ := divided (f:=j) hf ha hb hc hx hy Q
  refine ⟨_,_,hd.sub (hl.mul hd'),hk.sub (hl.mul hk'),?_⟩
  let e' := atThree j (algebraMap A Ω a) (σ X) (σ Y)
  change e' P = algebraMap A Ω l * e' Q at he
  change e' P - e P = _ at hp
  change e' Q - e Q = _ at hq
  linear_combination he - h - hp + algebraMap A Ω l * hq

end Septic.HasseWitt
