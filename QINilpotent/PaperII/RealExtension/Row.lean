module

public import QINilpotent.PaperII.RealExtension.Actions

/-! The real bracket identity on the tangent space to the highest orbit implies all marked relations after extension of scalars. -/
@[expose] public section
namespace QINilpotent.PaperII.RealLayers
open Module Set LieAlgebra
open Serre PeriodicModel
open scoped TensorProduct

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    {D : Pair ℝ L} {P : Submodule ℝ L} {θ : D.P →ₗ[ℝ] M}
    {x y a b : L} {u v : M} {n m : ℕ}
variable {N : Type*} [LieRing N] [LieAlgebra ℂ N] [LieAlgebra ℝ N] [IsScalarTower ℝ ℂ N]
    {C : Pair ℂ N} {i : L →ₗ⁅ℝ⁆ N}

def Kills (θ : D.P →ₗ[ℝ] M) (p : D.P) (m : ℕ) :=
  ∀ a, ∀ b : a ∈ D.k, iter (θ p) m (θ ⟨⁅a,p.val⁆,D.kp b p.property⟩) = 0

theorem iter_linear {W : Type*} [LieRing W] [LieAlgebra ℂ W] (x y z : W) (m : ℕ) :
    iter x m (y - Complex.I • z) = iter x m y - Complex.I • iter x m z := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iter_step,ih,lie_sub,lie_smul,iter_step,iter_step]

namespace RealForm
variable (f : RealForm D C i) {p : D.P}

theorem row (r : Kills θ p m) (A : N) (b : A ∈ C.k) :
    iter (f.extendMap θ (f.includeP p)) m
      (f.extendMap θ ⟨⁅A,i p.val⁆,C.kp b (f.odd _ p.property)⟩) = 0 := by
  let t (a : L) (h : a ∈ D.k) : D.P := ⟨⁅a,p.val⁆,D.kp h p.property⟩
  let x := t (f.re A) (f.re_even _ b)
  let y := t (f.re (Complex.I • A)) (f.re_even _ (C.k.smul_mem Complex.I b))
  have g : (⟨⁅A,i p.val⁆,C.kp b (f.odd _ p.property)⟩ : C.P) =
      f.includeP x - Complex.I • f.includeP y := by
    apply Subtype.ext
    change ⁅A,i p.val⁆ = i ⁅f.re A,p.val⁆ - Complex.I • i ⁅f.re (Complex.I • A),p.val⁆
    rw [i.map_lie,i.map_lie,← smul_lie,← sub_lie,f.split]
  have z (a : L) (h : a ∈ D.k) :
      iter (realIn (θ p)) m (realIn (θ (t a h))) = 0 := by
    rw [← map_iter,show iter (θ p) m (θ (t a h)) = 0 from r a h,map_zero]
  rw [g,map_sub,map_smul,extend_original,extend_original,extend_original,iter_linear,
    z _ (f.re_even _ b),z _ (f.re_even _ (C.k.smul_mem Complex.I b)),smul_zero,sub_zero]

end RealForm

end QINilpotent.PaperII.RealLayers
