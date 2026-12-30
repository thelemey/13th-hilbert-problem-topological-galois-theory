import Septic.TwoConjugates

/-! Записка 47, §2. Поле определения обоих графиков. После выбора
начала координат вне их объединения уравнения имеют вид
1 + aX + bT + cXT = 0 и 1 + dX + eT + fXT = 0. -/
namespace Septic.DiagramDoubleGraph
open IntermediateField Module
open scoped IntermediateField
variable {K N : Type} [Field K] [Field N] [Algebra K N]

/-- Восемь нетривиальных коэффициентов произведения. -/
structure Coeffs (E : IntermediateField K N) (a b c d e f : N) : Prop where
  x : a+d ∈ E
  y : b+e ∈ E
  xx : a*d ∈ E
  yy : b*e ∈ E
  xy : c+f+a*e+b*d ∈ E
  xxy : a*f+c*d ∈ E
  xyy : b*f+c*e ∈ E
  xxyy : c*f ∈ E

variable {E F : IntermediateField K N} {a b c d e f : N}

theorem Coeffs.swap (h : Coeffs E a b c d e f) : Coeffs E b a c e d f := by
  refine ⟨h.y,h.x,h.yy,h.xx,?_,h.xyy,h.xxy,h.xxyy⟩
  rw [show c+f+b*d+a*e = c+f+a*e+b*d by ring]
  exact h.xy

theorem Coeffs.lift (h : Coeffs E a b c d e f) (j : E ≤ F) : Coeffs F a b c d e f :=
  ⟨j h.x,j h.y,j h.xx,j h.yy,j h.xy,j h.xxy,j h.xyy,j h.xxyy⟩

theorem cancel_mem {u v : N} (hu : u ∈ F) (hn : u ≠ 0) (h : u*v ∈ F) : v ∈ F := by
  have he := F.div_mem h hu
  rwa [mul_comm u v,mul_div_cancel_right₀ _ hn] at he

/-- Подстановка однородной точки (1:-a) в коэффициенты при T и T²
сначала извлекает c-ab и f-ae. Вторая точка (1:-d) разделяет b и e. -/
theorem recover_coeffs (h : Coeffs F a b c d e f) (ha : a ∈ F) (hd : d ∈ F)
    (hne : a ≠ d) (hc : c ≠ a*b) :
    b ∈ F ∧ e ∈ F ∧ c ∈ F ∧ f ∈ F := by
  have H (r : N) (hr : r ∈ F) :
      r^2*(b+e) - r*(c+f+a*e+b*d) + (a*f+c*d) ∈ F :=
    F.add_mem (F.sub_mem (F.mul_mem (pow_mem hr 2) h.y) (F.mul_mem hr h.xy)) h.xxy
  have h₁ : c-a*b ∈ F := by
    apply cancel_mem (F.sub_mem hd ha) (sub_ne_zero.mpr hne.symm)
    convert H a ha using 1
    ring
  have h₂ : f-d*e ∈ F := by
    apply cancel_mem (F.sub_mem ha hd) (sub_ne_zero.mpr hne)
    convert H d hd using 1
    ring
  have h₃ : f-a*e ∈ F := by
    apply cancel_mem h₁ (sub_ne_zero.mpr hc)
    convert F.add_mem (F.sub_mem h.xxyy (F.mul_mem ha h.xyy))
      (F.mul_mem (pow_mem ha 2) h.yy) using 1
    ring
  have he : e ∈ F := by
    apply cancel_mem (F.sub_mem hd ha) (sub_ne_zero.mpr hne.symm)
    convert F.sub_mem h₃ h₂ using 1
    ring
  have hb : b ∈ F := by simpa using F.sub_mem h.y he
  refine ⟨hb,he,?_,?_⟩
  · simpa using F.add_mem h₁ (F.mul_mem ha hb)
  · simpa using F.add_mem h₂ (F.mul_mem hd he)

theorem split_pair {x y : N} (hs : x+y ∈ (⊥ : IntermediateField K N))
    (hp : x*y ∈ (⊥ : IntermediateField K N)) :
    ∃ F : IntermediateField K N, FiniteDimensional K F ∧ finrank K F ∣ 2 ∧ x ∈ F ∧ y ∈ F := by
  obtain ⟨s,hs'⟩ := mem_bot.mp hs
  obtain ⟨p,hp'⟩ := mem_bot.mp hp
  have he : x^2+algebraMap K N (-s)*x+algebraMap K N p = 0 := by
    rw [map_neg,hs',hp']
    ring
  obtain ⟨hi,hd⟩ := Descent.quadratic_bound_aux (-s) p he
  have hx : x ∈ K⟮x⟯ := mem_adjoin_simple_self K x
  refine ⟨K⟮x⟯,hi,hd,hx,?_⟩
  have hs'' : x+y ∈ K⟮x⟯ := (bot_le : (⊥ : IntermediateField K N) ≤ K⟮x⟯) hs
  simpa using (K⟮x⟯).sub_mem hs'' hx

theorem both_defined [CharZero N] (h : Coeffs (⊥ : IntermediateField K N) a b c d e f)
    (hc : c ≠ a*b) :
    ∃ F : IntermediateField K N, FiniteDimensional K F ∧ finrank K F ∣ 2 ∧
      a ∈ F ∧ b ∈ F ∧ c ∈ F ∧ d ∈ F ∧ e ∈ F ∧ f ∈ F := by
  by_cases hx : a = d
  · by_cases hy : b = e
    · subst d e
      let B : IntermediateField K N := ⊥
      have h₂ : (1:N)+1 ∈ B := B.add_mem B.one_mem B.one_mem
      have ha : a ∈ B := cancel_mem h₂ (by norm_num) (by simpa [add_mul] using h.x)
      have hb : b ∈ B := cancel_mem h₂ (by norm_num) (by simpa [add_mul] using h.y)
      have hs : c+f ∈ B := by
        simpa using B.sub_mem (B.sub_mem h.xy (B.mul_mem hb ha)) (B.mul_mem ha hb)
      obtain ⟨F,hi,hd,hc',hf'⟩ := split_pair hs h.xxyy
      have hj : B ≤ F := bot_le
      exact ⟨F,hi,hd,hj ha,hj hb,hc',hj ha,hj hb,hf'⟩
    obtain ⟨F,hi,hd,hb,he⟩ := split_pair h.y h.yy
    obtain ⟨ha,hd',hc',hf'⟩ := recover_coeffs (h.swap.lift (show (⊥ : IntermediateField K N) ≤ F from bot_le)) hb he hy
      (by rwa [mul_comm])
    exact ⟨F,hi,hd,ha,hb,hc',hd',he,hf'⟩
  obtain ⟨F,hi,hf',ha,hd⟩ := split_pair h.x h.xx
  obtain ⟨hb,he,hc',hf''⟩ := recover_coeffs (h.lift (show (⊥ : IntermediateField K N) ≤ F from bot_le)) ha hd hx hc
  exact ⟨F,hi,hf',ha,hb,hc',hd,he,hf''⟩

end Septic.DiagramDoubleGraph
