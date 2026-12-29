module

public import QINilpotent.PaperI.LoopComparison.Auto

/-! Return on a spatial flow of the original group, with no spanning assumption on the two letters. -/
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
set_option maxHeartbeats 900000 in
theorem loop_ray :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (A : SecondMark e I (avg θ)) (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0)
      (f : Flag.Frame (tensor V p) ι),
      let b₀ := h.firstMap D C I hn
      let g := fun l => errorSize V l e S θ
      GroupPowers e (FirstMap.inner (avg θ) I) (V.p.comp (avg θ)) f
        g (b₀.D C) (b₀.DOver V C (tensor V p).first) →
      ∀ Y ∈ derived e (FirstMap.inner (avg θ) I), ∀ w ∈ Icc (0:ℝ) (1/2),
        RayPower e (g (reader V p (A.ref Y))) Y w →
        ∀ b D₀ u, Schedule b D₀ u w →
        ∀ X ∈ FirstMap.over (avg θ) V (tensor V p).first, Relative e X Y b D₀ →
          RayPower e (g (reader V p (A.ref Y))) X u := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn A p kill f b₀ g powers Y hY w hw ray b D₀ u z X hX rel
  have yN := derived_le C (b₀.exp_mem C) hY
  have bounds := inner_bounds (D := D) C h mom I V hn
  have raw (l) := (bounds.length l).intrinsic (C := C) (b₀.exp_mem C)
    zero_le_one (fun Z _ => bounds.raw l Z)
  let N := c+m+1
  let W := Geometry.Free.model (Bool → ℝ) (show 0 < N by unfold N; omega)
  let v := Pi.basisFun ℝ Bool
  let x : Bool → L := fun t => cond t X Y
  have hx : ∀ j, x j ∈ FirstMap.inner (avg θ) I := by
    rintro (_|_); exact yN; exact hX.1
  have lc : c ≤ N := by unfold N; omega
  have lm : m ≤ N := by unfold N; omega
  obtain ⟨tr⟩ := free_trial Q C h mom W v x lc lm I V hn A p kill hx
  have hi : V.p (avg θ (x true)) ∈ (tensor V p).first := hX.2
  have hj : V.p (avg θ (x false)) = 0 := A.derived_zero V hY
  have into := Powers.hom_in W.H v (W.letter C lc v x) (b₀.exp_mem C) hx
  have ck := kappa Q C h mom hc I V hn A p kill f powers Y hY w hw ray
  let k := fun i => price e F A.ref V.p V.s (secondRow V p i)
  obtain ⟨P,π⟩ := deletion W v
  apply (power_on_letter C W v x lc (w := g (reader V p (A.ref Y))) true).mp
  refine loop_auto (f := f) z W.H v tr hi hj π ?_ ?_ ?_
    ((power_on_letter C W v x lc (w := g (reader V p (A.ref Y))) false).mpr ray)
    W.substitution
  · intro σ letters
    refine physical_comparison W.H v letters π (W.letter C lc v x true)
      (W.letter C lc v x false) ?_ C (b₀.exp_mem C) hX.1 hY bounds.length rel z.interval
      raw into f powers.ordinary ?_
    · intro l a p
      rw [tr.rows]; rfl
    intro i
    exact (powers.restricted i).ray (C.exp_mem (b₀.over_closed V (tensor V p).first)) hX
      (by have hp : 0 ≤ (f.w i:ℝ) := Rat.cast_nonneg.mpr (by linarith [(f.bounds i).1])
          positivity)
  · intro l
    exact (power_on_letter C W v x lc (w := g l) false).mpr
      (power_derived C (b₀.exp_mem C) hY zero_le_one (raw l))
  intro i r hr
  exact (power_on_letter C W v x lc (w := k (f.e i)) false).mpr (ck i r hr)

end QINilpotent.PaperI.Loops
