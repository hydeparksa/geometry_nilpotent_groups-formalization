module

public import QINilpotent.PaperI.AuditLoop.Theorem

/-! Paper I §10, le:kappa at both power infima, including an unattained endpoint. -/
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

include Q C h mom hc

theorem kappa_threshold :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (A : SecondMark e I (avg θ)) (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0)
      (f : Flag.Frame (tensor V p) ι),
      let b := h.firstMap D C I hn
      let g := fun l => errorSize V l e S θ
      let k := fun x => price e F A.ref V.p V.s (secondRow V p x)
      GroupPowers e (FirstMap.inner (avg θ) I) (V.p.comp (avg θ)) f
        g (b.D C) (b.DOver V C (tensor V p).first) →
      ∀ Y ∈ derived e (FirstMap.inner (avg θ) I),
      let w := threshold (RayPower e (g (reader V p (A.ref Y))) Y)
      ∀ i, threshold (RayPower e (k (f.e i)) Y) ≤ 1 - (f.w i:ℝ)/2 + w/2 := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn A p kill f b g k powers Y hY w i
  have bounds := inner_bounds (D := D) C h mom I V hn
  let l := reader V p (A.ref Y)
  have raw := (bounds.length l).intrinsic (C := C) (b.exp_mem C)
    zero_le_one (fun Z _ => bounds.raw l Z)
  have half := power_derived C (b.exp_mem C) hY zero_le_one raw
  have a := ray_height (by norm_num : (0:ℝ) ≤ 1/2) half
  have pos : 0 ≤ w := a.nonneg
  have le : w ≤ 1/2 := Height.le (by norm_num) half
  have wi : (f.w i:ℝ) ≤ 1 := by exact_mod_cast (f.bounds i).2
  apply Height.bound (by linarith)
  intro u hu
  let x := u - (1 - (f.w i:ℝ)/2 + w/2)
  have hx : 0 < x := sub_pos.mpr hu
  have lt : 1 - (f.w i:ℝ)/2 + min (1/2) (w+x)/2 < u := by
    have := min_le_right (1/2:ℝ) (w+x)
    dsimp [x] at this
    linarith
  apply kappa Q C h mom hc I V hn A p kill f powers Y hY (min (1/2) (w+x))
    ⟨le_min (by norm_num) (by linarith),min_le_left _ _⟩ _ i u lt
  rcases min_choice (1/2:ℝ) (w+x) with h' | h'
  · rw [h']; exact half
  · rw [h']; exact a.above (by change w < w+x; linarith)

end QINilpotent.PaperI.Loops
