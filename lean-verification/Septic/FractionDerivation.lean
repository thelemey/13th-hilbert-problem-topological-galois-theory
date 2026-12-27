import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

/-! Продолжение дифференцирования на поле частных. Уравнение
p = xq дифференцируется без выбора канонического знаменателя. -/
namespace Septic
namespace Fraction
variable {k A F : Type} [Field k] [CommRing A] [Field F] [Algebra k A] [Algebra k F]
    (f : A →ₐ[k] F) (δ : Derivation k A A)

def Graph (x u : F) : Prop :=
  ∃ p q : A, f q ≠ 0 ∧ f p = x * f q ∧ f (δ p) = u * f q + x * f (δ q)

theorem graph_total (sur : ∀ x : F, ∃ p q : A, x = f p / f q) (x : F) :
    ∃ u, Graph f δ x u := by
  obtain ⟨p,q,h⟩ := sur x
  by_cases hq : f q = 0
  · have hx : x = 0 := by rw [h,hq,div_zero]
    exact ⟨0,0,1,by simp [hx]⟩
  · refine ⟨(f (δ p) - x * f (δ q)) / f q, p, q, hq,
      ((eq_div_iff hq).mp h).symm, ?_⟩
    rw [div_mul_cancel₀ _ hq, sub_add_cancel]

theorem graph_unique (inj : Function.Injective f) {x u v : F}
    (hu : Graph f δ x u) (hv : Graph f δ x v) : u = v := by
  obtain ⟨p,q,hq,hp,hdp⟩ := hu
  obtain ⟨r,s,hs,hr,hdr⟩ := hv
  have he : p*s = r*q := inj (by rw [map_mul,map_mul,hp,hr]; ring)
  have h := congrArg (fun a => f (δ a)) he
  simp only [δ.leibniz, smul_eq_mul, map_add, map_mul, hp, hr, hdp, hdr] at h
  apply mul_right_cancel₀ (mul_ne_zero hq hs)
  calc
    u * (f q * f s) = (f p * f (δ s) + f s * f (δ p)) -
        (x * f q * f (δ s) + x * f s * f (δ q)) := by rw [hp,hdp]; ring
    _ = v * (f q * f s) := by rw [hp,hdp,h]; ring

theorem graph_add {x y u v : F} (hu : Graph f δ x u) (hv : Graph f δ y v) :
    Graph f δ (x+y) (u+v) := by
  obtain ⟨p,q,hq,hp,hdp⟩ := hu
  obtain ⟨r,s,hs,hr,hdr⟩ := hv
  refine ⟨p*s + r*q, q*s, by rw [map_mul]; exact mul_ne_zero hq hs, ?_, ?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,hp,hr]
    ring
  · simp only [δ.leibniz, smul_eq_mul, map_add, map_mul, hp, hr, hdp, hdr]
    ring

theorem graph_mul {x y u v : F} (hu : Graph f δ x u) (hv : Graph f δ y v) :
    Graph f δ (x*y) (x*v+y*u) := by
  obtain ⟨p,q,hq,hp,hdp⟩ := hu
  obtain ⟨r,s,hs,hr,hdr⟩ := hv
  refine ⟨p*r, q*s, by rw [map_mul]; exact mul_ne_zero hq hs, ?_, ?_⟩
  · rw [map_mul,map_mul,hp,hr]
    ring
  · simp only [δ.leibniz, smul_eq_mul, map_add, map_mul, hp, hr, hdp, hdr]
    ring

theorem extend (inj : Function.Injective f) (sur : ∀ x : F, ∃ p q : A, x = f p / f q) :
    ∃ d : Derivation k F F, ∀ a : A, d (f a) = f (δ a) := by
  choose D hD using graph_total f δ sur
  have he (a : A) : D (f a) = f (δ a) :=
    graph_unique f δ inj (hD _) ⟨a,1,by simp⟩
  have hadd (x y : F) : D (x+y) = D x+D y :=
    graph_unique f δ inj (hD _) (graph_add f δ (hD _) (hD _))
  have hmul (x y : F) : D (x*y) = x*D y+y*D x :=
    graph_unique f δ inj (hD _) (graph_mul f δ (hD _) (hD _))
  have hc (a : k) : D (algebraMap k F a) = 0 := by
    rw [← f.commutes, he, δ.map_algebraMap, map_zero]
  let d : Derivation k F F := {
    toFun := D
    map_add' := hadd
    map_smul' := fun a b => by
      change D (a • b) = a • D b
      rw [Algebra.smul_def, hmul, hc, mul_zero, add_zero, Algebra.smul_def]
    map_one_eq_zero' := by simpa using hc 1
    leibniz' := hmul }
  exact ⟨d,he⟩

end Fraction
end Septic
