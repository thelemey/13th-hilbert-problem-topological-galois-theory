import Septic.QuarticMotionFree

/-! Записка 62. §6. Выделение обратимого минора с ненулевой опорной координатой. -/
namespace Septic.QuarticMotion
open Equiv
open scoped Classical
variable {M I J : Type} [Field M] {u v w : I → M}

theorem Free.minor (h : Free u v w) :
    ∃ i j l, u i ≠ 0 ∧ vol ![u i,u j,u l] ![v i,v j,v l] ![w i,w j,w l] ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! hn
    exact one_ne_zero (h 1 0 0 (by simp [hn])).1
  obtain ⟨j,hj⟩ : ∃ j, u i * v j - u j * v i ≠ 0 := by
    by_contra! hn
    exact hi (h (-v i) (u i) 0 (by intro j;linear_combination hn j)).2.1
  suffices ∃ l, vol ![u i,u j,u l] ![v i,v j,v l] ![w i,w j,w l] ≠ 0 by
    obtain ⟨l,hl⟩ := this
    exact ⟨i,j,l,hi,hl⟩
  by_contra! hn
  apply hj
  refine (h (v i*w j-v j*w i) (u j*w i-u i*w j) _ ?_).2.2
  intro l
  have he : u i*v j*w l - u i*v l*w j - u j*v i*w l + u j*v l*w i +
      u l*v i*w j - u l*v j*w i = 0 := hn l
  linear_combination he

end Septic.QuarticMotion
