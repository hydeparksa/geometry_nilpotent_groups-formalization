module

public import QINilpotent.PaperI.LoopComparison.Infimum

/-! Paper I §10, le:loop. The bound holds with the class ratio, or with two when the derived direction commutes with the passive subgroup. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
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

include Q C h mom hc in
set_option maxHeartbeats 600000 in
theorem loop_bound :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (A : SecondMark e I (avg θ)) (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0)
      (f : Flag.Frame (tensor V p) ι),
      let b₀ := h.firstMap D C I hn
      let g := fun l => errorSize V l e S θ
      GroupPowers e (FirstMap.inner (avg θ) I) (V.p.comp (avg θ)) f
        g (b₀.D C) (b₀.DOver V C (tensor V p).first) →
      ∀ α ∈ Ioc (1:ℝ) 2,
      ∀ Y ∈ derived e (FirstMap.inner (avg θ) I),
      let l := reader V p (A.ref Y)
      let s := threshold (PowerOn (b₀.DOver V C (tensor V p).first) (g l))
      let w := threshold (RayPower e (g l) Y)
      l ∈ (Traces.radical (tensor V p)).dualAnnihilator →
      (∀ X ∈ FirstMap.over (avg θ) V (tensor V p).first,
        ∀ b : ℝ, b ≤ 2 → Relative e X Y b (drop α b)) →
      s ≤ (2 - α*s)*w := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn A p kill f b₀ g powers α ha Y hY l s w hl relative
  have bounds := inner_bounds (D := D) C h mom I V hn
  have sub : b₀.DOver V C (tensor V p).first ≤ b₀.D C := fun _ h => h.1
  have raw := (bounds.length l).intrinsic (C := C) (b₀.exp_mem C)
    zero_le_one (fun Z _ => bounds.raw l Z)
  apply loop_infimum ha (initial_passive powers (bounds.rows.restrict sub) l hl)
    (power_derived C (b₀.exp_mem C) hY zero_le_one raw)
  intro w hw ray b u z
  apply (sub_length (bounds.length l) sub).intrinsic (C := C)
    (C.exp_mem (b₀.over_closed V (tensor V p).first)) z.positive_u.le
  intro X hX
  exact loop_ray Q C h mom hc I V hn A p kill f powers Y hY w hw ray b _ u z X hX
    (relative X hX b z.high.le)

end QINilpotent.PaperI.Loops
