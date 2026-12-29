module

public import QINilpotent.PaperI.FreeThree.Central

/-! To realise a scalar tensor, put the functional it defines in its
first variable into degree two. Evaluation then gives the third bracket. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module
open scoped ContDiff

namespace Cubic
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (τ : Triple V ℝ)

abbrev Space (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V × (V →L[ℝ] ℝ) × ℝ

noncomputable def pair (v w : V) : V →L[ℝ] ℝ := ((τ.T.flip v).flip w).toContinuousLinearMap

theorem pair_eval (u v w : V) : pair τ v w u = τ.T u v w := rfl

noncomputable def bracket : Space V →ₗ[ℝ] Space V →ₗ[ℝ] Space V :=
  LinearMap.mk₂ ℝ (fun x y => (0,pair τ x.1 y.1,y.2.1 x.1 - x.2.1 y.1))
    (by intros; ext <;> simp [pair_eval]; abel)
    (by intros; ext <;> simp [pair_eval,mul_sub])
    (by intros; ext <;> simp [pair_eval]; abel)
    (by intros; ext <;> simp [pair_eval,mul_sub])

theorem triple (x y z : Space V) :
    bracket τ x (bracket τ y z) = (0,0,τ.T x.1 y.1 z.1) := by
  ext <;> simp [bracket,pair_eval]

noncomputable def law : Three (Space V) where
  br := bracket τ
  skew x y := by
    ext <;> simp [bracket,pair_eval,neg_sub]
    exact τ.skew _ _ _
  cyclic x y z := by
    rw [triple,triple,triple]
    exact Prod.ext (by simp) (Prod.ext (by simp) (τ.cyclic x.1 y.1 z.1))
  stop x y z w := by
    rw [triple]
    ext <;> simp [bracket]

noncomputable def incl : V →ₗ[ℝ] Space V := LinearMap.inl ℝ V _

noncomputable def top : Space V →ₗ[ℝ] ℝ := (LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)

theorem read (u v w : V) :
    top ((law τ).chart.ad (incl u) ((law τ).chart.ad (incl v) (incl w))) = τ.T u v w := by
  rw [Three.ad,Three.ad]
  exact congrArg top (triple τ (incl u) (incl v) (incl w))

end Cubic

end QINilpotent.PaperI.Geometry.Free
