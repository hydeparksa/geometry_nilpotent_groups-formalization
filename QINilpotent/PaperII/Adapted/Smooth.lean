module

public import QINilpotent.PaperII.Adapted.Action

/-! Smoothness tests in finite dimension. The multilinear expansion
also makes the passage from algebraic to continuous exterior powers
independent of a choice of norm. -/
@[expose] public section
namespace QINilpotent.PaperII.Adapted
open Module Filter Topology Set Metric
open scoped RealInnerProductSpace InnerProduct ContDiff

 

theorem smooth_operators {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : X → E →L[ℝ] F} (h : ∀ v, ContDiff ℝ ∞ fun x => f x v) :
    ContDiff ℝ ∞ f := by
  let b := Module.finBasis ℝ E
  let r : (Fin (finrank ℝ E) → F) →ₗ[ℝ] (E →L[ℝ] F) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (b.constr ℝ).toLinearMap
  have eq : f = r.toContinuousLinearMap ∘ (fun x j => f x (b j)) := by
    funext x
    have d : (f x).toLinearMap = b.constr ℝ (fun j => f x (b j)) :=
      b.ext (fun j => (b.constr_basis ℝ (fun k => f x (b k)) j).symm)
    exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun d v
  rw [eq]
  exact r.toContinuousLinearMap.contDiff.comp (contDiff_pi.mpr fun j => h (b j))

theorem multi_cont {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (ι → E) →ₘₗ[ℝ] F) : Continuous f := by
  classical
  let b := Module.finBasis ℝ E
  let a := fun x : ι → E => fun i j => b.coord j (x i)
  have eq : ⇑f = fun x => ∑ r : ι → Fin (finrank ℝ E),
      (∏ i, a x i (r i)) • f (fun i => b (r i)) := by
    funext x
    have d := f.map_sum (α := fun _ => Fin (finrank ℝ E)) (fun i j => a x i j • b j)
    have u (i : ι) : ∑ j, a x i j • b j = x i := b.sum_repr (x i)
    simp only [u] at d
    refine d.trans (Finset.sum_congr rfl fun r _ => ?_)
    exact f.map_smul_univ (fun i => a x i (r i)) (fun i => b (r i))
  rw [eq]
  exact continuous_finsetSum _ fun r _ => (continuous_finsetProd _ fun i _ =>
    (b.coord (r i)).continuous_of_finiteDimensional.comp (continuous_apply i)).smul continuous_const

end QINilpotent.PaperII.Adapted
