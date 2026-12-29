module

public import QINilpotent.PaperI.TraceZero.Source
public import QINilpotent.PaperI.TraceSource.Actual

/-! Paper I §11, Proposition on the trace. The conclusion depends only on the first marking, and the proof is independent of the chosen second marking. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {F : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D) {c : ℕ} (C : CentralFiltration e c)
    (h : F.Marked e S θ) (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
variable {ι : Type*} [Fintype ι] (hc : OnCompacts μ F.b)

universe w
variable (FR : Heat.Input.{0,w})
include Q C h mom hc FR


set_option maxHeartbeats 1000000 in
theorem pr_trace :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0)
      (f : Flag.Frame (tensor V p) ι),
      let b₀ := h.firstMap D C I hn
      let g := fun l => errorSize V l e S θ
      GroupPowers e (FirstMap.inner (avg θ) I) (V.p.comp (avg θ)) f
        g (b₀.D C) (b₀.DOver V C (tensor V p).first) →
      ∀ B : Submodule ℝ U, radical (tensor V p) ≤ B →
      ∀ {κ : Type*} [Fintype κ] (X : κ → L),
        Submodule.span ℝ (range X) = FirstMap.inner (avg θ) I ⊓ B.comap (V.p.comp (avg θ)) →
        Condition (tensor V p) ((V.p.comp (avg θ)) ∘ X) →
        Result (tensor V p) B S (b₀.DOver V C B)
          (fun l => Scalar.integral e S ((eta V.p θ).flip l)) g := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn p kill f b₀ g powers B le κ _ X span cond
  obtain ⟨A⟩ := second_mark D C h I V hn
  let E := source Q C h mom hc I V hn A p kill f powers
  have zero (g : G) : E.k 0 g 2 = 0 := by
    have hh : Loops.raw e F A.ref V.p V.s (secondRow V p 0) g = 0 := by
      funext ω
      rw [Loops.raw,secondRow_apply,map_zero,zero_lie,map_zero]
      rfl
    change price e F A.ref V.p V.s (secondRow V p 0) g 2 = 0
    simp [price,hh]
  exact E.result FR zero le X span cond

end QINilpotent.PaperI.Traces
