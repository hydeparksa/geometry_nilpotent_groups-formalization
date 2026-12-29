module

public import QINilpotent.PaperI.MovingPrefix.Power

/-! Linear functionals of any fixed polynomial in the relative change average term by term. Accordingly, every linear constraint valid almost surely holds at the deterministic replacement. -/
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

variable [TopologicalSpace K]
variable {f σ A} {s t : WithTop ℚ} {u v : K → ℝ} {a b : ℝ}

variable [FiniteDimensional ℝ V] (c : ∀ x, Continuous (fun k => A k x))

variable [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure σ] [Fintype ι]
    {J U : Module.End ℝ V} (proj : Projects f J) (tri : Triangular f U)

variable (mom : OrderMoments f σ A)
    (det : Raises f (changeBy J U 1)) (rand : ∀ᵐ k ∂σ, Raises f (changeBy J U (A k)))

theorem split_operator {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Basis ι ℝ E) (D : Module.End ℝ E) :
    D = ∑ i, LinearMap.smulRightₗ (b.coord i) (D (b i)) := by
  ext x
  rw [LinearMap.sum_apply]
  conv => lhs; rw [← b.sum_repr x,map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul D _ _

noncomputable def truncation {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : Module.End ℝ E) (coeff : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, coeff i • N^i

include c proj tri mom det rand

theorem OrderMoments.dual_power (n : ℕ) (p : Dual ℝ (Module.End ℝ V)) :
    Prefix f σ A ⊤ (fun k => p (changeBy J U (A k) ^ n)) (p (changeBy J U 1 ^ n)) := by
  let q (i : ι) := p.comp (LinearMap.smulRightₗ (f.e.coord i))
  have he (D : Module.End ℝ V) : p D = ∑ i, q i (D (f.e i)) := by
    conv => lhs; rw [split_operator f.e D,map_sum]
    rfl
  rw [show (fun k => p (changeBy J U (A k) ^ n)) = _ from funext fun _ => he _,
    he (changeBy J U 1 ^ n)]
  exact Prefix.sum c fun i => mom.power_prefix c proj tri det rand _ _ (q i) (.inl rfl)

theorem OrderMoments.polynomial (coeff : ℕ → ℝ) (n : ℕ)
    (p : Dual ℝ (Module.End ℝ V)) :
    (∫ k, p (truncation (changeBy J U (A k)) coeff n) ∂σ) =
      p (truncation (changeBy J U 1) coeff n) := by
  simp only [truncation,map_sum,map_smul,smul_eq_mul]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [integral_const_mul,(mom.dual_power c proj tri det rand i p).value]
  · intro i _
    exact ((mom.dual_power c proj tri det rand i p).cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _

theorem OrderMoments.polynomial_mem (coeff : ℕ → ℝ) (n : ℕ) (Y : Submodule ℝ (Module.End ℝ V))
    (ok : ∀ᵐ k ∂σ, truncation (changeBy J U (A k)) coeff n ∈ Y) :
    truncation (changeBy J U 1) coeff n ∈ Y := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff Y _).mp
  intro p hp
  rw [← mom.polynomial c proj tri det rand coeff n p]
  exact (integral_congr_ae (ok.mono fun _ hk =>
    (Submodule.mem_dualAnnihilator p).mp hp _ hk)).trans (integral_zero K ℝ)

end QINilpotent.PaperI.Moving
