module

public import QINilpotent.PaperII.Sobolev.ProjectedGradient

/-! Euclidean matrix coordinates for the projected gradient inequality.
The same basis is used for the input and the output of the block. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set
open scoped ContDiff

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (v : Basis ι ℝ V)
    (A : Submodule ℝ (EuclideanSpace ℝ (ι × ι)))

open scoped RealInnerProductSpace

noncomputable def entries : (V →L[ℝ] V) →L[ℝ] EuclideanSpace ℝ (ι × ι) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun T => WithLp.toLp 2 (fun p : ι × ι => v.coord p.1 (T (v p.2)))
    map_add' := by intro T S; ext p; simp
    map_smul' := by intro t T; ext p; simp }

theorem entries_apply (T : V →L[ℝ] V) (p : ι × ι) :
    entries v T p = v.coord p.1 (T (v p.2)) := rfl

theorem entries_injective : Function.Injective (entries v) := by
  intro T S h
  have eq : T.toLinearMap = S.toLinearMap := by
    refine v.ext fun j => v.ext_elem fun a => ?_
    exact congrArg (fun x : EuclideanSpace ℝ (ι × ι) => x (a,j)) h
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun eq x

theorem entries_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ T, ‖T‖^2 ≤ C * ‖entries v T‖^2 := by
  obtain ⟨f,h⟩ := (entries v).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (entries_injective v))
  refine ⟨‖f.toContinuousLinearMap‖^2,sq_nonneg _,fun T => ?_⟩
  have eq : f.toContinuousLinearMap (entries v T) = T := DFunLike.congr_fun h T
  have b := f.toContinuousLinearMap.le_opNorm (entries v T)
  rw [eq] at b
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) b 2

noncomputable def normalPart : (V →L[ℝ] V) →L[ℝ] EuclideanSpace ℝ (ι × ι) :=
  Aᗮ.starProjection.comp (entries v)

end QINilpotent.PaperII.Energy
