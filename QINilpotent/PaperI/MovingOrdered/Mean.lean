module

public import QINilpotent.PaperI.MovingOrdered.Variance

/-! The component markings have the identity as their mean. A common deterministic restriction must therefore be the identity. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {K : Type*} [MeasurableSpace K] (σ : Measure K) (A : K → Module.End ℝ V)

variable {f σ A} [TopologicalSpace K] [CompactSpace K] [BorelSpace K]
    [IsProbabilityMeasure σ] [FiniteDimensional ℝ V]
    (h : OrderMoments f σ A) (c : ∀ x, Continuous (fun k => A k x))

variable [Fintype ι]
include h c

theorem OrderMoments.mean (x : V) (p : Dual ℝ V) : (∫ k, p (A k x) ∂σ) = p x := by
  let g (j : ι) (k : K) := f.e.coord j x * p (A k (f.e j))
  have int (j : ι) : Integrable (g j) σ :=
    (continuous_const.mul (p.continuous_of_finiteDimensional.comp (c (f.e j)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (k : K) : p (A k x) = ∑ j, g j k := by
    conv => lhs; rw [← f.e.sum_repr x,map_sum,map_sum]
    simp only [map_smul,smul_eq_mul,g,Basis.coord_apply]
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => int j)]
  simp only [g,integral_const_mul,h.one]
  conv => rhs; rw [← f.e.sum_repr x,map_sum]
  simp only [map_smul,smul_eq_mul,Basis.coord_apply]

theorem OrderMoments.deterministic {x y : V} (he : ∀ᵐ k ∂σ, A k x = y) : y = x := by
  apply (evalEquiv ℝ V).injective
  apply LinearMap.ext
  intro p
  have t := h.mean c x p
  rw [integral_congr_ae (show (fun k => p (A k x)) =ᵐ[σ] fun _ => p y from
    he.mono (fun k hk => congrArg p hk)),integral_const,probReal_univ,one_smul] at t
  exact t

theorem OrderMoments.fixed {J : Submodule ℝ V} {U : Module.End ℝ V}
    (he : ∀ᵐ k ∂σ, ∀ x ∈ J, A k x = U x) :
    ∀ᵐ k ∂σ, ∀ x ∈ J, A k x = x :=
  he.mono fun _ hk x hx =>
    (hk x hx).trans (h.deterministic c (he.mono fun _ hi => hi x hx))

end QINilpotent.PaperI.Moving
