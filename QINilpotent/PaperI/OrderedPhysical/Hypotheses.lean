module

public import QINilpotent.PaperI.TransportForms.Frame
public import QINilpotent.PaperI.WordPower.Intrinsic

/-! Power and primitive estimates used from the trace and transport
arguments. All powers are on the indicated physical subgroups. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Geometry
open scoped Classical ENNReal
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {F : Transport.Frame T ι}
    {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {f : Dual ℝ U → G → Hilbert μ}
    {c k : ℕ} {C : CentralFiltration e c}
    {N : Submodule ℝ L} {P : L →ₗ[ℝ] U} {D J : Subgroup G}

structure Rates (T : Triple U ℝ) (D J : Subgroup G)
    (w : Dual ℝ U → G → ℝ≥0∞ → ℝ) : Prop where
  regular : ∃ t : ℝ, 0 ≤ t ∧ t < 1/2 ∧
    ∀ l ∈ (radical T).dualAnnihilator, PowerOn D (w l) t
  passive : ∃ s : ℝ, 0 ≤ s ∧ s < 1/3 ∧
    ∀ l ∈ (radical T).dualAnnihilator, PowerOn J (w l) s
  measured : ∀ l ∈ T.common.dualAnnihilator, ∀ b : ℝ, 2/3 < b → PowerOn J (w l) b

def NoPrimitive (e : ExpChart G L) (S : Action G (Hilbert μ)) (N : Submodule ℝ L)
    (P : L →ₗ[ℝ] U) (T : Triple U ℝ) (d : U) (f : Dual ℝ U → G → Hilbert μ) : Prop :=
  ∀ Y ∈ N, P Y = d → ∀ l ∈ (radical T).dualAnnihilator,
    (∃ p : Hilbert μ, PolyMoments μ p ∧ ∀ t : ℝ,
      f l (e.exp (t • Y)) = S.T (e.exp (t • Y)) p - p) → l = 0

theorem x_regular (F : Transport.Frame T ι) (j : ι) :
    F.x j ∈ (radical T).dualAnnihilator :=
  (Submodule.mem_dualAnnihilator _).mpr (F.vanish j)

theorem x_nonzero (F : Transport.Frame T ι) (j : ι) : F.x j ≠ 0 := by
  intro h
  have E := F.eval j j
  rw [h,LinearMap.zero_apply,ite_eq_left rfl] at E
  exact zero_ne_one E

end Ordered

end QINilpotent.PaperI
