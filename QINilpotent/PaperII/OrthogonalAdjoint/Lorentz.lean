module

public import QINilpotent.PaperII.OrthogonalAdjoint.Detect

/-! In signature with one negative coordinate, a vector orthogonal to a coordinate null line has positive square whenever it has a non-zero component off the plane. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {I : Type*} [DecidableEq I] [Fintype I] {t i j k : I}
    {s : Signs ℝ I} {X Y : Matrix I I ℝ} {a u v : I → ℝ} {r : ℝ}
    {N : Submodule ℝ (Matrix I I ℝ)}
attribute [local instance 100] LieRing.ofAssociativeRing

structure Lorentz (s : Signs ℝ I) (t : I) : Prop where
  time : s.ε t = -1
  space : ∀ i, i ≠ t → s.ε i = 1

def ray (t i : I) (r : ℝ) : I → ℝ := Pi.single t 1 + r • Pi.single i 1

namespace Lorentz
variable (h : Lorentz s t)
include h

theorem pair_ray (b : i ≠ t) (u : I → ℝ) (r : ℝ) :
    s.form (ray t i r) u = -(u t) + r * u i := by
  rw [s.form_symm,ray,s.form_add,s.form_smul,Signs.form,Signs.form,
    dotProduct_single_one,dotProduct_single_one]
  simp [Signs.flat,h.time,h.space i b]

theorem null (b : i ≠ t) (p : r * r = 1) : s.form (ray t i r) (ray t i r) = 0 := by
  rw [h.pair_ray b]
  simp [ray,b,b.symm,p]

theorem positive (b : i ≠ t) (p : r*r = 1) (c : j ≠ t) (e : j ≠ i)
    (m : s.form (ray t i r) u = 0) (n : u j ≠ 0) : 0 < s.form u u := by
  rw [h.pair_ray b,neg_add_eq_zero] at m
  have g : u t * u t = u i * u i := by rw [m,mul_mul_mul_comm,p,one_mul]
  let f (k : I) := s.ε k * u k * u k
  have z : f t + f i = 0 := by
    dsimp only [f]
    rw [h.time,h.space _ b,neg_one_mul,one_mul,neg_mul,g,neg_add_cancel]
  change 0 < ∑ k, f k
  have y : i ∈ Finset.univ.erase t := Finset.mem_erase.mpr ⟨b,Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),← Finset.add_sum_erase _ _ y,
    ← add_assoc,z,zero_add]
  apply Finset.sum_pos'
  · intro k l
    dsimp only [f]
    rw [h.space k (Finset.mem_erase.mp (Finset.mem_erase.mp l).2).1,one_mul]
    exact mul_self_nonneg _
  refine ⟨j,by simp [e,c],?_⟩
  dsimp only [f]
  rw [h.space _ c,one_mul]
  exact mul_self_pos.mpr n

end Lorentz

end QINilpotent.PaperII.OrthogonalModel
