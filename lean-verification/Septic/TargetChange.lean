import Septic.TargetFrame

/-! Записка 47. Пропорциональность матриц равносильна одной
и той же дробно-линейной замене в цели обеих стрелок. -/
namespace Septic.Diagram
variable {M : Type} [Field M] {B C : Presentation M} {x t : Label → M}
    {A U W : Form M} {z : Row M} {p q : M}

theorem area_smul (a : M) (u v : Vec M) : area u (a • v) = a * area u v := by
  simp [area]; ring

theorem smul_area (a : M) (u v : Vec M) : area (a • u) v = a * area u v := by
  simp [area]; ring

theorem Presentation.target_iff (h : C.Through x t) :
    B.SameTarget C ↔ Scaled B.matrix C.matrix := by
  refine ⟨SameTarget.scaled,?_⟩
  rintro ⟨s,hs,hm⟩
  obtain ⟨⟨i,j,hc⟩,⟨m,n,hr⟩,_⟩ := h
  have hb : area (B.l i) (B.l j) ≠ 0 := by
    have hh := B.minor i j m n
    rw [hm,hm,hm,hm] at hh
    have he : area (B.l i) (B.l j) * area (B.r m) (B.r n) =
        s ^ 2 * (area (C.l i) (C.l j) * area (C.r m) (C.r n)) := by
      rw [← hh,← C.minor]
      ring
    exact left_ne_zero_of_mul (he.symm ▸ mul_ne_zero (pow_ne_zero _ hs) (mul_ne_zero hc hr))
  let T := changeFrame (B.l i) (B.l j) (C.l i) (C.l j)
  let f := area (B.l i) (B.l j)
  let g := s * area (C.l i) (C.l j)
  have hg : g ≠ 0 := mul_ne_zero hs hc
  have hR (l) : T (B.r l) = g • C.r l := changeFrame_right (hm i l) (hm j l)
  have hL (l) : T (B.l l) = f • C.l l := by
    have he (r) : area (T (B.l l)) (C.r r) = area (f • C.l l) (C.r r) := by
      apply mul_left_cancel₀ hg
      rw [← area_smul,← hR,smul_area]
      unfold T f g
      rw [changeFrame_area,show area (B.l l) (B.r r) = s * area (C.l l) (C.r r) from hm l r]
      ring
    exact area_ext hr (he m) (he n)
  obtain ⟨a,b,c,d,he,ht⟩ := changeFrame_matrix (B.l i) (B.l j) (C.l i) (C.l j)
  exact ⟨a,b,c,d,f,g,by rw [he]; exact mul_ne_zero hb hc,hb,hg,
    fun l => (ht _).trans (hL l),fun l => (ht _).trans (hR l)⟩

theorem Scaled.symm {H : Form M} (h : Scaled A H) : Scaled H A := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a⁻¹,inv_ne_zero ha,fun i l => by rw [he,inv_mul_cancel_left₀ ha]⟩

theorem Scaled.trans {H K : Form M} (h : Scaled A H) (g : Scaled H K) : Scaled A K := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,hf⟩ := g
  exact ⟨a*b,mul_ne_zero ha hb,fun i j => by rw [he,hf,mul_assoc]⟩

end Septic.Diagram
