module

public import QINilpotent.PaperI.MotionLog.Start

/-! The corrected second displacement has a linear start for each flow of the marked cocycle. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d} {N : Submodule ℝ M} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {p : M →ₗ[ℝ] U} {q : Dual ℝ M} {B : U →ₗ[ℝ] Dual ℝ U}
variable (h : F.Marked e S θ) (mom : ∀ a, PolyMoments μ (rep (θ a)))
    (Q : LayerPair d N p q B) (hn : Concentrated N θ) {J : Subgroup G}
    (inner : ∀ g ∈ J, mean μ (θ (e.exp.symm g)) ∈ N)

include h mom

theorem Marked.row_start (l : Dual ℝ M) (X : L) :
    LinearStart (fun t p => lpNorm (fun ω => l (F.b (e.exp (t • X)) ω)) p μ) := by
  have he := (h.velocity X).linear l
  simp only [map_zero] at he
  exact he.linear_start ((mom X).linear l)

theorem Marked.corrected_start (p : M →ₗ[ℝ] U) (q : Dual ℝ M) (B : U →ₗ[ℝ] Dual ℝ U)
    (X : L) (v : U) : LinearStart (fun t i => lpNorm (fun ω =>
      corrected p q B (t • v) (F.b (e.exp (t • X)) ω)) i μ) := by
  have hh := (h.row_start mom q X).correct (h.row_start mom ((B v).comp p) X)
    (fun t => (F.moments _).linear q)
  have he (t : ℝ) (x : M) : corrected p q B (t • v) x = q x - (t/2) • (B v).comp p x := by
    simp only [corrected,map_smul,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul]
    ring
  simp_rw [he]
  exact hh

end Cocycle

end QINilpotent.PaperI.Scaling
