module

public import QINilpotent.PaperI.LoopStrict.List
public import QINilpotent.PaperI.LoopStrict.Choice

/-! For each passive bracket row the lower bound follows by returning to every ordinary direction. -/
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

include Q C h mom in
set_option maxHeartbeats 800000 in
theorem lower_row :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0)
      (f : Flag.Frame (tensor V p) ι),
      let b₀ := h.firstMap D C I hn
      let g := fun l => errorSize V l e S θ
      GroupPowers e (FirstMap.inner (avg θ) I) (V.p.comp (avg θ)) f
        g (b₀.D C) (b₀.DOver V C (tensor V p).first) →
      ∀ x : U, ∀ Y ∈ FirstMap.over (avg θ) V (tensor V p).first,
      let l := ((tensor V p).T x).flip (V.p (avg θ Y))
      let t := threshold (PowerOn (b₀.D C) (g l))
      let s := threshold (PowerOn (b₀.DOver V C (tensor V p).first) (g l))
      t/(2-t) ≤ s := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p kill f b₀ g powers x Y hY l t s
  have hl : l ∈ (Traces.radical (tensor V p)).dualAnnihilator :=
    passive_regular (show V.p (avg θ Y) ∈ (tensor V p).first from hY.2) _
  have bounds := inner_bounds (D := D) C h mom I V hn
  have sub : b₀.DOver V C (tensor V p).first ≤ b₀.D C := fun _ h => h.1
  have hp := initial_whole powers bounds.rows l hl
  have hq := initial_passive powers (bounds.rows.restrict sub) l hl
  have ht : t ≤ 1/2 := Height.le (by norm_num) hp
  have S₀ := group_height (by norm_num) hq
  by_contra! hlt
  obtain ⟨a,w,u,ha,hw,hu,hu',hm,hs⟩ := choose_lower ht S₀.nonneg hlt
  have mY := C.exp_mem (b₀.over_closed V (tensor V p).first)
  have ray := (S₀.above hw).ray mY hY (S₀.nonneg.trans hw.le)
  apply (not_le_of_gt hu')
  apply Height.le hu.le
  apply (bounds.length l).intrinsic (C := C) (b₀.exp_mem C) hu.le
  intro X hX
  let N := c+m+1
  let W := Geometry.Free.model (Bool → ℝ) (show 0 < N by unfold N; omega)
  let v := Pi.basisFun ℝ Bool
  let z : Bool → L := fun t => cond t X Y
  have hz : ∀ j, z j ∈ FirstMap.inner (avg θ) I := by
    rintro (_|_); exact hY.1; exact hX
  have lc : c ≤ N := by unfold N; omega
  have lm : m ≤ N := by unfold N; omega
  obtain ⟨sys⟩ := free_system Q C h mom W v z lc lm I V hn p kill hz
  apply (power_on_letter C W v z lc (w := g l) true).mp
  refine lower_list (f := f) W.H v sys ha hu (by linarith) hm hs ?_ ?_ ?_ x
    ((power_on_letter C W v z lc (w := g l) false).mpr ray) W.substitution
  · intro j
    have hj : 0 ≤ (f.w j:ℝ) := Rat.cast_nonneg.mpr (by linarith [(f.bounds j).1])
    exact (power_on_letter C W v z lc (w := g (reading f j)) false).mpr
      ((powers.restricted j).ray mY hY (by positivity))
  · intro j
    have hj : 0 ≤ (f.w j:ℝ) := Rat.cast_nonneg.mpr (by linarith [(f.bounds j).1])
    exact (power_on_letter C W v z lc (w := g (reading f j)) true).mpr
      ((powers.ordinary j).ray (b₀.exp_mem C) hX hj)
  intro j b
  exact (power_on_letter C W v z lc (w := g j) b).mpr (bounds.raw j _)

end QINilpotent.PaperI.Loops
