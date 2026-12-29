module

public import QINilpotent.PaperI.TraceZero.Transport
public import QINilpotent.PaperI.UpperScalar.Theorem

/-! The scalar chain from the least realisation through §§9–13. Each trace bound is obtained on the actual inner list. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open Traces Transport

universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {F : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D) {c : ℕ} (C : CentralFiltration e c)
    {Z : Change e S d} (h : F.Marked e S Z.θ) (mom : ∀ t, PolyMoments μ (rep (Z.θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (reg : UniformFirst e (ordinary F (Q.project 0)))
    {B : Set G} {R : Set H} (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G))
    (cpt : IsCompact R) (r₁ : R ∈ 𝓝 (1 : H)) {K : ℕ}
    (qi : ∀ ω, WordQI B R K (originalMap F ω))
    (hc : OnCompacts μ F.b) (one : ∀ ω, F.b 1 ω = 0)

include Q C h mom reg b₀ b₁ cpt r₁ qi hc one
universe w
variable (FR : Heat.Input.{0,w})
include FR

theorem scalar_of_least :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U)
      (_least : F.Least e S I.toSubmodule) (hz : Cocycle.Realising I.toSubmodule Z)
      (p : Dual ℝ M) (_read : Reading I p (avg Z.ψ)),
      let b := hz.firstMap D C h I rfl
      let T := tensor V p
      let m₀ := V.p.comp (avg Z.ψ)
      let N := FirstMap.inner (avg Z.ψ) I
      let ρ := V.act (avg Z.ψ)
      let f := scalar e S (eta V.p Z.ψ)
      Kernels.Inputs T e S N m₀ (b.D C) (b.DOver V C T.first) f ∧
      (∀ a x, ρ a x ∈ T.first) ∧
      ∀ {n : ℕ} (A : Diagonal T (Fin n)),
        NoPrimitive e S N m₀ T A.d f ∧
        HiddenPowers A (b.D C) (b.DOver V C T.first) (b.DOver V C T.common)
          (fun l => errorSize V l e S Z.ψ) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V least hz p read b T m₀ N ρ f
  have act := hz.changed D h Q
  have hn := (Cocycle.concentrated_iff D I).mp hz.attained
  have poly := h.after_moments D C mom (hz.gauge h) (hz.twisted D h)
  obtain ⟨frame⟩ := Flag.frame T
  have powers := th_powers D Q h.acts hz.log act C poly reg b₀ b₁ cpt r₁ qi hc one
    I V hn p read.kill frame
  have trace := Traces.trace_bounds Q C act poly (hc.adjust Q hz.log) FR I V hn p read.kill
    frame powers ρ
  have E := marked_transport Q C act poly (hc.adjust Q hz.log) I V hn p read
    (realised_minimal D C h mom I V least hz) frame powers trace
  exact scalar_results Q C act poly I V hn p read.kill E

end QINilpotent.PaperI.Upper
