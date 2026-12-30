import Septic.SignOpenConditions

/-! Записка 48, §8. Исключение первых трёх столбцов.
После умножения на квадрат знаменателя производная двойного отношения
есть скорость с общим множителем Вандермонда плюс квадратный полином.
Критерий применяется к обоим минорам на тех же метках. -/

namespace Septic.SignJet
variable {K : Type} [Field K]

def delta (x : Fin 7 → K) := (x 1-x 2)*(x 1-x 0)*(x 0-x 2)

def slope {K : Type} [CommRing K] (x v : Fin 7 → K) (i : Fin 7) :=
  ((v i-v 0)*(x 1-x 2)+(x i-x 0)*(v 1-v 2))*((x i-x 2)*(x 1-x 0)) -
  (x i-x 0)*(x 1-x 2)*((v i-v 2)*(x 1-x 0)+(x i-x 2)*(v 1-v 0))

theorem elimination (x v : Fin 7 → K) :
    ∃ a b c : K, ∀ i, slope x v i =
      a + x i*b + (x i)^2*c + delta x*v i := by
  let r := (x 1-x 2)*v 0
  let s := (x 2-x 0)*v 1
  let t := (x 0-x 1)*v 2
  refine ⟨r*x 1*x 2 + s*x 2*x 0 + t*x 0*x 1,
    -(r*(x 1+x 2) + s*(x 2+x 0) + t*(x 0+x 1)),r+s+t,?_⟩
  intro i
  unfold slope delta
  unfold r s t
  ring

theorem trivial_rows (x v : Fin 7 → K) :
    slope x v 0 = 0 ∧ slope x v 1 = 0 ∧ slope x v 2 = 0 := by
  unfold slope
  constructor
  · ring
  constructor <;> ring

theorem invert {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    A.det ≠ 0 ↔ ∀ w, A.mulVec w = 0 → w = 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro h w hw
    exact h (hw.trans A.mulVec_zero.symm)
  · intro h u w he
    apply sub_eq_zero.mp
    apply h
    rw [Matrix.mulVec_sub,he,sub_self]

theorem delta_ne {x : Fin 7 → K} (hi : Function.Injective x) : delta x ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hi.ne (by decide)))
    (sub_ne_zero.mpr (hi.ne (by decide)))) (sub_ne_zero.mpr (hi.ne (by decide)))

def base2 (t : Fin 7 → K) (p : K) (i : Fin 7) := (t i+p)^2

def speeds2 (t b : Fin 7 → K) (p : K) : Fin 2 → Fin 7 → K :=
  ![fun i => 2*(t i+p), fun i => 2*(t i+p)*b i]

def reduced2 (x : Fin 7 → K) (v : Fin 2 → Fin 7 → K) :
    Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => slope x (v j) (![3,4] i)

theorem reduce2 (t b : Fin 7 → K) (p : K)
    (hi : Function.Injective (base2 t p)) (hm : (five t b p).det ≠ 0) :
    (reduced2 (base2 t p) (speeds2 t b p)).det ≠ 0 := by
  let x := base2 t p
  let v := speeds2 t b p
  have hd : delta x ≠ 0 := delta_ne hi
  apply (invert _).mpr
  intro w hw
  change (reduced2 x v).mulVec w = 0 at hw
  let u := fun i => v 0 i * w 0 + v 1 i * w 1
  have hlin (i : Fin 7) : slope x u i = slope x (v 0) i * w 0 + slope x (v 1) i * w 1 := by
    unfold slope
    unfold u
    ring
  have hr (j : Fin 2) : slope x u (![3,4] j) = 0 := by
    rw [hlin]
    have hh := congrFun hw j
    simpa [reduced2,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,add_assoc] using hh
  have hz (i : Fin 5) : slope x u (Fin.castLE (by decide) i) = 0 := by
    obtain ⟨h0,h1,h2⟩ := trivial_rows x u
    rcases (by decide : ∀ a : Fin 5, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) i with
    rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact hr 0
    · exact hr 1
  obtain ⟨a,l,c,he⟩ := elimination x u
  let z : Fin 5 → K := ![a,l,c,delta x*w 0,delta x*w 1]
  have hk : (five t b p).mulVec z = 0 := by
    funext i
    have hh := (he _).symm.trans (hz i)
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,five,z]
    let k : Fin 7 := Fin.castLE (by decide) i
    let y := t k+p
    change a + y^2*l + (y^2)^2*c + delta x*
      (2*y*w 0 + 2*y*b k*w 1) = 0 at hh
    unfold y k at hh
    exact Eq.trans (by ring) hh
  have h := (invert _).mp hm z hk
  funext j
  rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) j with
    rfl | rfl
  · exact (mul_eq_zero.mp (show delta x*w 0 = 0 from congrFun h 3)).resolve_left hd
  · exact (mul_eq_zero.mp (show delta x*w 1 = 0 from congrFun h 4)).resolve_left hd

def base3 (t : Fin 7 → K) (p q : K) (i : Fin 7) := ((t i+p)^2+q)^2

def speeds3 (t b : Fin 7 → K) (p q : K) : Fin 3 → Fin 7 → K :=
  ![fun i => 4*(t i+p)*((t i+p)^2+q),
    fun i => 2*((t i+p)^2+q), fun i => 4*(t i+p)*((t i+p)^2+q)*b i]

def reduced3 {K : Type} [CommRing K] (x : Fin 7 → K) (v : Fin 3 → Fin 7 → K) :
    Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => slope x (v j) (![3,4,5] i)

theorem reduce3 (t b : Fin 7 → K) (p q : K)
    (hi : Function.Injective (base3 t p q)) (hm : (six t b p q).det ≠ 0) :
    (reduced3 (base3 t p q) (speeds3 t b p q)).det ≠ 0 := by
  let x := base3 t p q
  let v := speeds3 t b p q
  have hd : delta x ≠ 0 := delta_ne hi
  apply (invert _).mpr
  intro w hw
  change (reduced3 x v).mulVec w = 0 at hw
  let u := fun i => v 0 i * w 0 + v 1 i * w 1 + v 2 i * w 2
  have hlin (i : Fin 7) : slope x u i = slope x (v 0) i * w 0 + slope x (v 1) i * w 1 + slope x (v 2) i * w 2 := by
    unfold slope
    unfold u
    ring
  have hr (j : Fin 3) : slope x u (![3,4,5] j) = 0 := by
    rw [hlin]
    have hh := congrFun hw j
    simpa [reduced3,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,add_assoc] using hh
  have hz (i : Fin 6) : slope x u (Fin.castLE (by decide) i) = 0 := by
    obtain ⟨h0,h1,h2⟩ := trivial_rows x u
    rcases (by decide : ∀ a : Fin 6, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) i with
    rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact hr 0
    · exact hr 1
    · exact hr 2
  obtain ⟨a,l,c,he⟩ := elimination x u
  let z : Fin 6 → K := ![a,l,c,delta x*w 0,delta x*w 1,delta x*w 2]
  have hk : (six t b p q).mulVec z = 0 := by
    funext i
    have hh := (he _).symm.trans (hz i)
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,six,z]
    let k : Fin 7 := Fin.castLE (by decide) i
    let y := t k+p
    change a + (y^2+q)^2*l + ((y^2+q)^2)^2*c + delta x*
      (4*y*(y^2+q)*w 0 + 2*(y^2+q)*w 1 + 4*y*(y^2+q)*b k*w 2) = 0 at hh
    unfold y k at hh
    exact Eq.trans (by ring) hh
  have h := (invert _).mp hm z hk
  funext j
  rcases (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) j with
    rfl | rfl | rfl
  · exact (mul_eq_zero.mp (show delta x*w 0 = 0 from congrFun h 3)).resolve_left hd
  · exact (mul_eq_zero.mp (show delta x*w 1 = 0 from congrFun h 4)).resolve_left hd
  · exact (mul_eq_zero.mp (show delta x*w 2 = 0 from congrFun h 5)).resolve_left hd

end Septic.SignJet
