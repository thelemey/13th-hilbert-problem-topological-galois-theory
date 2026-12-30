import Septic.TorusTorsor
import Septic.TorusUnpaid

/-! Записка 57. §3. Достижимость для самого торсора, включая сохранение нумерации геометрических точек. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)
variable {E : IntermediateField k Ω} {d : ℕ}

open Descent

def SignModel (E : IntermediateField k Ω) (y : Fin n → Ω) (d : ℕ) : Prop :=
  ∃ (D : IntermediateField k E) (_ : Algebra.trdeg k D ≤ d) (p : Polynomial E)
    (hp : p.map (algebraMap E Ω) = poly y), SignedDescent D y hp

theorem SignModel.forget (h : SignModel E y d) : Descends E (wave y) d := by
  obtain ⟨D,ht,p,hp,R,hr,ha,hf,_,_,e,_⟩ := h
  exact ⟨p,hp,D,ht,R,hr,ha,hf,⟨e⟩⟩

variable [CharZero Ω]
include hi hy

theorem sign_model (he : generated k x ≤ E) (s : Finset (Fin n))
    (hs : ∀ i ∈ s, y i ∈ E) (hd : (univ \ s).card ≤ d) : SignModel E y d := by
  obtain ⟨D,c,w,ht,hh,hn,hc⟩ := unused_params hi hy he s hs hd
  obtain ⟨p,hp,_⟩ := equation hi hy
  let q := p.map (inclusion he).toRingHom
  have hq : q.map (algebraMap E Ω) = poly y := by
    unfold q
    rw [Polynomial.map_map]
    exact hp
  exact ⟨D,ht,q,hq,signed_descent hh hn c hc hq (wave_injective hi hy)⟩

theorem sign_upper (d : ℕ) :
    ∃ E, generated k x ≤ E ∧ 0 < extensionDegree (generated k x) E ∧
      extensionDegree (generated k x) E ≤ 2^(n-d) ∧ SignModel E y d := by
  obtain ⟨E,s,he,hp,hu,hs,hc⟩ := choose_base (k:=k) hy d
  exact ⟨E,he,hp,hu,sign_model hi hy he s hs hc⟩

end Septic.Torus
