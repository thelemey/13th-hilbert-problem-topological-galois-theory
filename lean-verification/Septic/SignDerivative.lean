import Septic.SignCrossCriterion
import Septic.Constants

/-! Записка 48, §8. Ранг поля двойных отношений по произвольным
дифференцированиям. Формула отношения применяет принятую в записке 41
нумерацию, включая нулевое значение частного при нулевом знаменателе. -/
namespace Septic.SignJet
open IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n : ℕ}

def ratio (x : Fin 7 → M) (i : Fin 7) :=
  ((x i-x 0)*(x 1-x 2)) / ((x i-x 2)*(x 1-x 0))

noncomputable abbrev rank (k : Type) [Field k] [Algebra k M] (x : Fin 7 → M) :=
  Algebra.trdeg k (adjoin k (Set.range (ratio x)))

theorem derivative {x : Fin 7 → M} (hi : Function.Injective x) (δ : Derivation k M M)
    {i : Fin 7} (h : i ≠ 2) :
    slope x (δ ∘ x) i = ((x i-x 2)*(x 1-x 0))^2 * δ (ratio x i) := by
  let a := (x i-x 0)*(x 1-x 2)
  let b := (x i-x 2)*(x 1-x 0)
  have hb : b ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (hi.ne h))
    (sub_ne_zero.mpr (hi.ne (by decide)))
  have he : a = b * ratio x i := (mul_div_cancel₀ _ hb).symm
  have hh := congrArg δ he
  rw [δ.leibniz b (ratio x i),smul_eq_mul,smul_eq_mul] at hh
  have hu : slope x (δ ∘ x) i = δ a * b - a * δ b := by
    simp [slope,a,b,δ.leibniz,add_comm,mul_comm]
  change _ = b^2 * δ (ratio x i)
  rw [hu,hh,he]
  ring

theorem lower [CharZero M] {x : Fin 7 → M} (hi : Function.Injective x)
    (d : Fin n → Derivation k M M) (s : Fin n → Fin 7) (hs : ∀ i, s i ≠ 2)
    (hd : (Matrix.of fun i j => slope x (d j ∘ x) (s i)).det ≠ 0) :
    (n : Cardinal) ≤ rank k x := by
  let y := ratio x ∘ s
  let A := Matrix.of fun i j => d j (y i)
  let b := fun i => ((x (s i)-x 2)*(x 1-x 0))^2
  have he : (Matrix.of fun i j => slope x (d j ∘ x) (s i)) =
      Matrix.of fun i j => b i * A i j := by
    ext i j
    exact derivative hi (d j) (hs i)
  rw [he, Matrix.det_mul_column] at hd
  have ha : AlgebraicIndependent k y := by
    apply (wedge_ne_iff_independent k y).mp
    intro hz
    have hh := wedge_det d y
    rw [hz,map_zero] at hh
    exact right_ne_zero_of_mul hd hh.symm
  let D := adjoin k (Set.range (ratio x))
  let z : Fin n → D := fun i => ⟨_,subset_adjoin k _ (Set.mem_range_self (s i))⟩
  have hz : AlgebraicIndependent k z := AlgebraicIndependent.of_comp D.val ha
  simpa using hz.cardinalMk_le_trdeg

theorem three [CharZero M] {x : Fin 7 → M} (hm : Algebra.trdeg k M = 3)
    (hi : Function.Injective x) (d : Fin 3 → Derivation k M M)
    (hd : (reduced3 x (fun j => d j ∘ x)).det ≠ 0) : rank k x = 3 := by
  let D := adjoin k (Set.range (ratio x))
  refine le_antisymm ((trdeg_le_of_injective D.val D.val.injective).trans hm.le) ?_
  simpa using lower hi d ![3,4,5] (by decide) hd

theorem two [CharZero M] {x : Fin 7 → M} (hm : Algebra.trdeg k M = 3)
    (hi : Function.Injective x) (d : Fin 2 → Derivation k M M)
    (hd : (reduced2 x (fun j => d j ∘ x)).det ≠ 0)
    (δ : Derivation k M M) (hne : δ ≠ 0) (hz : ∀ i, δ (x i) = 0) :
    rank k x = 2 := by
  have hl : 2 ≤ rank k x := by simpa using lower hi d ![3,4] (by decide) hd
  have h : adjoin k (Set.range (ratio x)) ≤ constants δ := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    have hx : ∀ i, x i ∈ constants δ := hz
    exact div_mem (mul_mem (sub_mem (hx i) (hx 0)) (sub_mem (hx 1) (hx 2)))
      (mul_mem (sub_mem (hx i) (hx 2)) (sub_mem (hx 1) (hx 0)))
  have hu : rank k x < 3 := lt_of_le_of_lt
    (trdeg_le_of_injective (inclusion h) (inclusion h).injective) (trdeg_constants δ hne hm)
  refine le_antisymm (le_of_not_gt fun h' => hu.not_ge ?_) hl
  have hh := Order.succ_le_iff.mpr h'
  have he : Order.succ (2 : Cardinal) = 3 := by
    convert Cardinal.succ_natCast 2 using 1
    norm_num
  exact he ▸ hh

theorem translate (x : Fin 7 → M) (q : M) :
    ratio (fun i => x i + q) = ratio x := by
  funext i
  simp [ratio,add_sub_add_right_eq_sub]

/-- Совместный вывод обоих рангов. Данные о скоростях кривой
имеют тот же порядок кванторов, что и в лемме 2 записки 47. -/
theorem row_two [CharZero M] {t b : Fin 7 → M} {p q u : M}
    (hm : Algebra.trdeg k M = 3) (ht : Function.Injective t)
    (hi : AlgebraicIndependent k ![p,q,u])
    (hu : ∀ (δ : Derivation k M M) i, δ (t i) = b i * δ u)
    (h5 : (five t b p).det ≠ 0) (h6 : (six t b p q).det ≠ 0) :
    let v := fun i => (t i+p)^2 + q
    Function.Injective v ∧ Function.Injective (fun i => v i ^ 2) ∧
      rank k v = 2 ∧ rank k (fun i => v i ^ 2) = 3 := by
  obtain ⟨d,hd⟩ := coordinates_of_independent hi
  have hp0 : d 0 p = 1 := by simpa using hd 0 0
  have hq0 : d 0 q = 0 := by simpa using hd 1 0
  have hu0 : d 0 u = 0 := by simpa using hd 2 0
  have hp1 : d 1 p = 0 := by simpa using hd 0 1
  have hq1 : d 1 q = 1 := by simpa using hd 1 1
  have hu1 : d 1 u = 0 := by simpa using hd 2 1
  have hp2 : d 2 p = 0 := by simpa using hd 0 2
  have hq2 : d 2 q = 0 := by simpa using hd 1 2
  have hu2 : d 2 u = 1 := by simpa using hd 2 2
  let x := base2 t p
  let z := base3 t p q
  have dx (δ : Derivation k M M) (i : Fin 7) :
      δ (x i) = 2*(t i+p)*(b i * δ u + δ p) := by
    simp [x,base2,δ.leibniz_pow,smul_eq_mul,nsmul_eq_mul,hu]
    ring
  have dz (δ : Derivation k M M) (i : Fin 7) :
      δ (z i) = 2*(x i+q)*(δ (x i) + δ q) := by
    change δ ((x i+q)^2) = _
    simp [δ.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
    ring
  have ix : Function.Injective x := by
    intro i j h
    have hh := congrArg (d 0) h
    simp only [dx,hp0,hu0,mul_zero,zero_add,mul_one] at hh
    exact ht (add_right_cancel (mul_left_cancel₀ two_ne_zero hh))
  have iz : Function.Injective z := by
    intro i j h
    have hh := congrArg (d 1) h
    simp only [dz,dx,hq1,hp1,hu1,mul_zero,add_zero,zero_add,mul_one] at hh
    exact ix (add_right_cancel (mul_left_cancel₀ two_ne_zero hh))
  let e : Fin 2 → Derivation k M M := ![d 0,d 2]
  have h₂ : (fun j => e j ∘ x) = speeds2 t b p := by
    funext j i
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) j with rfl | rfl
    all_goals simp [e,speeds2,dx,hu0,hp0,hu2,hp2]
  have h₃ : (fun j => d j ∘ z) = speeds3 t b p q := by
    funext j i
    rcases (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) j with rfl | rfl | rfl
    all_goals
      simp only [Function.comp_apply,dz,dx]
      simp [x,base2,speeds3,hu0,hp0,hq0,hu1,hp1,hq1,hu2,hp2,hq2] <;> ring
  have hne : d 1 ≠ 0 := by
    intro he
    rw [he] at hq1
    exact zero_ne_one hq1
  have hr : rank k x = 2 := by
    refine two hm ix e ?_ (d 1) hne ?_
    · rw [h₂]
      exact reduce2 t b p ix h5
    · intro i
      simp [dx,hp1,hu1]
  have hs : rank k z = 3 := by
    apply three hm iz d
    rw [h₃]
    exact reduce3 t b p q iz h6
  refine ⟨fun i j he => ix (add_right_cancel he),iz,?_,hs⟩
  change rank k (fun i => x i + q) = 2
  unfold rank
  rw [translate]
  exact hr

end Septic.SignJet
