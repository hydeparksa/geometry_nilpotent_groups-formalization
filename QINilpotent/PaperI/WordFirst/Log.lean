module

public import QINilpotent.PaperI.WordRates.Log
public import QINilpotent.PaperI.CentredGauge.Actual
public import QINilpotent.PaperI.InnerScaling.Theorem

/-! The logarithm of the cocycle restricted to marked words. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open Cuts PaperII Detection Mark Scaling Filter Topology MeasureTheory PaperII.Weak
open scoped NNReal ENNReal Pointwise

universe u
variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {Ω T : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A R M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {d : ExpChart R M} {m : ℕ} (Q : CentralFiltration d m)
    {a : ExpChart A T} {n : ℕ} (P : CentralFiltration a n)
    {F : Cocycle μ A d} {S : Action A (Hilbert μ)}
    {θ : T →ₗ[ℝ] Values M (Hilbert μ)}
    {u : G →* A} (hu : Continuous u)

def origins (F : Cocycle μ A d) (u : G →* A) : Origins μ G :=
  ⟨fun g => F.shift (u g),fun _ => F.mp _⟩

noncomputable def wordLog (F : Cocycle μ A d) (u : G →* A) :=
  atWord H (fun x => F.b (u x))

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    (v : F.Velocity a θ) {N : Submodule ℝ M} (hN : d.ideal N)
    (hθ : Cocycle.Concentrated N θ) (inner : ∀ g, mean μ (θ (a.exp.symm (u g))) ∈ N)

include v Q hN hθ inner in
omit [MetricSpace G] [IsIsometricSMul G G] [IsTopologicalGroup G] [IsTopologicalGroup A]
    [FiniteDimensional ℝ T] in
theorem log_inner (g : G) : ∀ᵐ ω ∂μ, F.b (u g) ω ∈ N := by
  simpa only [one_smul,a.exp.apply_symm_apply] using
    v.inner_log Q hN hθ (a := a.exp.symm (u g)) (inner g) 1

include v Q hu P in
theorem actual_path (hc : OnCompacts μ F.b) :
    let _ := ExpChart.lieRing Q.smooth
    let _ := ExpChart.lieAlgebra Q.smooth
    ∀ (I : LieIdeal ℝ M), Cocycle.Concentrated I.toSubmodule θ →
    ∀ (b : FirstMap a (avg θ) I) (W : Piece I (second I) U),
      (∀ g, u g ∈ b.D P) →
      IntrinsicPath W (cuts H (origins F u)) (wordLog H F u) := by
  let _ := ExpChart.lieRing Q.smooth
  let _ := ExpChart.lieAlgebra Q.smooth
  intro _ _ I h b W k
  have hi := log_inner Q (u := u) v (N := I.toSubmodule) (fun _ _ hz => I.lie_mem hz) h k
  apply log_path H W (hc.comp hu) hi
  intro x y
  filter_upwards [hi x,(F.mp (u x)).quasiMeasurePreserving.ae (hi y),F.rule (u x) (u y)]
    with ω hx hy he
  rw [map_mul,he]
  exact product_at Q I hx hy

end QINilpotent.PaperI.Geometry
