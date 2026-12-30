import Septic.QuarticMotionFirst

/-! Записка 62. §4. Результат второй операции при условии леммы 4. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}

variable [CharZero M] {a b c : M}

omit [CharZero M] in
theorem derivative_degree (hb : B.natDegree = 4) (D : Derivation k M M) (r t d a b c : M) :
    (C (D r) * B + C (D t) * J a b c + C t * U (D a) (D b) (D c) + C (D d)).natDegree ≤ 4 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
  refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans (U_degree ..)))
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hb.le)
    ((natDegree_C_mul_le _ _).trans (J_degree ..)))

theorem second_iff (hf : Family k 7 3 (septic a b c)) (hx : RootLabels a b c x)
    (hb : B.natDegree = 4) (hD : D ≠ 0) (hd : ∀ i, D (values x B i) = 0)
    (hu : ¬First D x (U (D a) (D b) (D c))) :
    Second D x Q ↔ ∃ r d : M, Q = C r * B + C d := by
  have hw := fun P => first_iff (Q:=P) hf hx hb hD hd
  constructor
  · intro h
    obtain ⟨r,t,d,rfl⟩ := (hw Q).mp h.first
    obtain ⟨_,A,hA,hrep⟩ := h
    have he := only_one hx.inj hA.1 (derivative_degree hb D r t d a b c)
      hrep (derive_combination hx hd r t d)
    obtain ⟨r',t',d',h'⟩ := (hw A).mp hA
    have hz : t = 0 := by
      by_contra ht
      apply hu
      refine (hw _).mpr ⟨(r'-D r)/t,(t'-D t)/t,(d'-D d)/t,?_⟩
      apply mul_left_cancel₀ (show C t ≠ (0 : M[X]) from C_ne_zero.mpr ht)
      have hr (m : M) : C t * C (m/t) = C m := by rw [← map_mul,mul_div_cancel₀ _ ht]
      rw [mul_add,mul_add,← mul_assoc,← mul_assoc (C t) _ (J a b c),hr,hr,hr,
        map_sub,map_sub,map_sub]
      linear_combination h' - he
    exact ⟨r,d,by simp [hz]⟩
  rintro ⟨r,d,rfl⟩
  have hh (s v : M) : First D x (C s * B + C v) :=
    (hw _).mpr ⟨s,0,v,by simp⟩
  refine ⟨(hh r d).1,_,hh (D r) (D d),?_⟩
  intro i
  simp only [values,eval_add,eval_mul,eval_C,map_add,D.leibniz,smul_eq_mul,
    show D (eval (x i) B) = 0 from hd i]
  ring

end Septic.QuarticMotion
