module

public import QINilpotent.PaperI.JointCycle.Fourth
public import QINilpotent.PaperI.SmoothCycle.Cycle
public import QINilpotent.PaperI.SpatialFourth.Action

/-! The rows of the normal form provide the two lifted velocities required for the cancellation of a cycle. -/
@[expose] public section
namespace QINilpotent.PaperI.OneThird
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {α : L →ₗ[ℝ] Hilbert μ} (P : Spatial S) (strong : S.Strong)
variable [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {M : Type*} [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M]
    [LieModule.IsNilpotent M M]
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {ψ : L →ₗ[ℝ] Values M (Hilbert μ)} {I : LieIdeal ℝ M} {V : Piece I (second I) U}
    (hS : Stationary S) {c : ℕ} (C : CentralFiltration e c)
    (h : MC e S ψ) (hn : Attains I ψ)
    (mom : ∀ a l, All (eta V.p ψ a l))
    {f : Dual ℝ M} {n : ℕ}

variable (D : Diagonal V f n) (reg : ∀ i a v, D.x i (V.act (avg ψ) a v) = 0)
    (win : ∀ i : Fin n, Windows e S ((eta V.p ψ).flip (D.x i)))

include P strong hS C h hn reg win

theorem row_growth (i : Fin n) :
    Growth (fun g p => size p (Scalar.integral e S (D.alpha (ψ := ψ) i) g)) :=
  (win i).growth P strong C (D.closed hS C.smooth h hn reg i)

include mom in
theorem third_rows (R : FourthAction S) : ThirdRows R e ψ V D := by
  intro i
  have ha : ∀ a, All (D.alpha (ψ := ψ) i a) := fun a => mom a _
  have hb : ∀ a, All (D.passive (ψ := ψ) i a) := fun a => mom a _
  exact ⟨Scaling.lift ha (by norm_num),Scaling.lift hb (by norm_num),
    Scaling.fourth ha,Scaling.fourth hb,
    (row_growth P strong hS C h hn D reg win i).fourth (Scaling.fourth ha)⟩

theorem th_third_rows {B : Set G} (hB : IsCompact B) :
    let w := moment (fun i => Scalar.integral e S ((eta V.p ψ).flip (D.x i)))
    (∃ K : ℝ≥0∞ → ℝ, Allowance K ∧ ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
      Summable (fun n => normalised B w n p ^ p.toReal) ∧
      (∑' n, normalised B w n p ^ p.toReal) ^ p.toReal⁻¹ ≤ K p) ∧
    ∀ p : ℝ≥0∞, p ≠ ∞ → Little B (fun g => w g p) :=
  th_third P strong C win (D.closed hS C.smooth h hn reg) hB

end QINilpotent.PaperI.OneThird
