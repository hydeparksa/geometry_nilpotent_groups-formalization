module

public import QINilpotent.PaperII.ShortProbes.Observations

/-! The rows in short:rows satisfy the hypotheses for the multiset induction. In the complex derivative, the current parameter cancels before any summation. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Flow Variation MatrixGroup Orbit RowCriterion
open Complex
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] {J : Subgroup (V ≃ₗ[ℝ] V)}
    {T : Submodule ℝ (V →L[ℝ] V)} {d : Loss.System J T W}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {i : d.row 0 →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {e' : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {Q : Stratified e' D' j c'} [LocallyCompactSpace N] [IsIsometricSMul N N]
    (P : Projected d H Q μ)
    {σ : ℂ →L[ℝ] d.row 0} {x y : G}

namespace Projected

def GoodJet (σ : ℂ →L[ℝ] d.row 0) (x : G) :=
  ∀ (r : Probe d σ) (v : d.row 0), relativeD H P.F (P.observation σ r) x v =
    signal r (P.u x) v

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] [LocallyCompactSpace G]
  [IsIsometricSMul G G] [LocallyCompactSpace N] [IsIsometricSMul N N] in
theorem parameters_equal (A : PrincipalPlane d e i σ) (q : P.GoodJet σ x)
    (t : P.GoodJet σ y)
    (a : Level (jets H P.F σ (P.observation σ)) (fun _ => True) x y) :
    P.u x = P.u y := by
  ext1 s
  refine signal_recover A.pair A.scaled (n := (slot d s).card+1) ?_ s (Nat.lt_succ_self _)
  intro r _
  rw [← q,← t]
  exact a r trivial

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] [LocallyCompactSpace G]
  [IsIsometricSMul G G] [LocallyCompactSpace N] [IsIsometricSMul N N] in
theorem parameters_zero (A : PrincipalPlane d e i σ) (q : P.GoodJet σ x)
    (a : ∀ r, jets H P.F σ (P.observation σ) r x = 0) : P.u x = 0 := by
  ext1 s
  refine signal_recover A.pair A.scaled (v := 0) (n := (slot d s).card+1) ?_ s
    (Nat.lt_succ_self _)
  intro r _
  rw [← q,signal_zero]
  exact a r

theorem earlier_control (A : PrincipalPlane d e i σ) (r : Probe d σ) :
    Controlled H μ P.F σ (P.observation σ) (fun k => order k < order r)
      (twist H P.F σ (P.observation σ r)) := by
  filter_upwards [(P.all_area A.single).avoid ((P.signal_ae A).mono fun _ q _ => q)] with y h
  constructor
  · intro x fx u
    have q := h x (mem_univ _) fx
    have a : ∀ k : Probe d σ, order k < order r → signal k (P.u x) (σ 1) = signal k 0 (σ 1) := by
      intro k b
      rw [← q,signal_zero]
      exact u k b
    have l := signal_lower r (P.u x) 0 (fun s m =>
      signal_recover A.pair A.scaled a s (slot_mono d m))
    rw [twist,q,q,l,signal_zero,signal_zero,smul_zero,sub_zero]
  intro x z fx fz _ t
  have q := h x (mem_univ _) fx
  have c := h z (mem_univ _) fz
  have a : ∀ k : Probe d σ, order k < order r →
      signal k (P.u x) (σ 1) = signal k (P.u z) (σ 1) := by
    intro k b
    rw [← q,← c]
    exact t k b
  rw [twist,twist,q,q,c,c]
  exact signal_lower r _ _ (fun s m => signal_recover A.pair A.scaled a s (slot_mono d m))

theorem rows (A : PrincipalPlane d e i σ) :
    TriangularRows H μ P.F σ (P.observation σ) order :=
  ⟨P.all_area A.single,P.global,A.flat,plane_splits A.pair,P.observation_lip,
    P.observation_bounded,P.earlier_control A⟩

end Projected

end QINilpotent.PaperII.Short
