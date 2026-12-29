module

public import QINilpotent.PaperI.TraceSource.Data

/-! The physical hypotheses for the trace come from §9, the two markings, and the proved estimates on loops. -/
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

set_option maxHeartbeats 800000 in
noncomputable def source :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (hn : Attains I θ)
      (_A : SecondMark e I (avg θ)) (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0)
      (f : Flag.Frame (tensor V p) ι),
      let b₀ := h.firstMap D C I hn
      let g := fun l => errorSize V l e S θ
      GroupPowers e (FirstMap.inner (avg θ) I) (V.p.comp (avg θ)) f
        g (b₀.D C) (b₀.DOver V C (tensor V p).first) →
      Source e S f := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn A p kill f b₀ g powers
  have bounds := inner_bounds (D := D) C h mom I V hn
  let n := c+m+1
  have lc : c ≤ n := by unfold n; omega
  have lm : m ≤ n := by unfold n; omega
  refine {
    c := c
    n := n
    bound := lc
    positive := Nat.succ_pos _
    C := C
    N := FirstMap.inner (avg θ) I
    D := b₀.D C
    P := V.p.comp (avg θ)
    J := b₀.DOver V C
    mark := (reader V p).comp A.ref
    u := fun l => Scalar.integral e S ((eta V.p θ).flip l)
    k := fun x => price e F A.ref V.p V.s (secondRow V p x)
    spatial := h.acts.spatial
    strong := h.strong
    row := fun l => ⟨_,actual_row D C h mom I V hn l⟩
    inner := b₀.exp_mem C
    over := fun B => C.exp_mem (b₀.over_closed V B)
    onto := ?_
    zero := fun _ hY => A.derived_zero V hY
    bracket := ?_
    len := bounds.length
    rows := bounds.rows
    raw := bounds.raw
    powers := powers
    strict := Loops.strict Q C h mom hc I V hn p kill f powers
    base := raw_derived D C h mom hc I V hn A p kill
    kappa := Loops.kappa Q C h mom hc I V hn A p kill f powers
    trial := ?_
  }
  · intro x
    obtain ⟨X,hX⟩ := b₀.marking_onto V x
    exact ⟨X.val,X.property,hX⟩
  · intro X hX Y hY
    rw [LinearMap.comp_apply,reader_congr V p kill (A.ad X Y)]
    apply LinearMap.ext
    intro x
    rw [reader_bracket V p kill (A.inner hX) (A.inner hY),A.agree,A.agree]
    rfl
  intro κ W _ _ _ F' v X hx
  exact free_trial Q C h mom F' v X lc lm I V hn A p kill hx

end QINilpotent.PaperI.Traces
