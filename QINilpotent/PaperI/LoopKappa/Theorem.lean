module

public import QINilpotent.PaperI.LoopKappa.Auto

/-! Paper I §10, le:kappa. Every derived flow has the asserted physical power bound on each second coordinate. -/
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
set_option maxHeartbeats 800000 in
theorem kappa :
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
      ∀ Y ∈ derived e (FirstMap.inner (avg θ) I), ∀ w ∈ Icc (0:ℝ) (1/2),
        RayPower e (g (reader V p (A.ref Y))) Y w →
        ∀ i u, 1 - (f.w i:ℝ)/2 + w/2 < u → RayPower e (k (f.e i)) Y u := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn A p kill f b g k powers Y hY w hw ray i u hu
  have yN := derived_le C (b.exp_mem C) hY
  have bounds := inner_bounds (D := D) C h mom I V hn
  have raw (l : ι) := raw_derived D C h mom hc I V hn A p kill (f.e l) Y hY
  suffices hh : Kappa.AtHeight f (fun l d => RayPower e (k (f.e l)) Y d) (1+w/2) from
    hh i u (by unfold Kappa.half; linarith)
  refine Kappa.close f _ hw (fun i u hu => (raw i).1.raise hu) ?_
  intro l d a z hz κ
  obtain ⟨X,hX⟩ := b.marking_onto V (f.e l)
  let N := c+m+1
  let W := Geometry.Free.model (Bool → ℝ) (show 0 < N by unfold N; omega)
  let v := Pi.basisFun ℝ Bool
  let x : Bool → L := fun t => cond t X.val Y
  have hx : ∀ j, x j ∈ FirstMap.inner (avg θ) I := by
    rintro (_|_); exact yN; exact X.property
  have lc : c ≤ N := by unfold N; omega
  have lm : m ≤ N := by unfold N; omega
  obtain ⟨tr⟩ := free_trial Q C h mom W v x lc lm I V hn A p kill hx
  have hi : V.p (avg θ (x true)) = f.e l := hX
  have hj : V.p (avg θ (x false)) = 0 := A.derived_zero V hY
  have zero (g : G) : k 0 g 2 = 0 := by
    have hh : Loops.raw e F A.ref V.p V.s (secondRow V p 0) g = 0 := by
      funext ω
      rw [Loops.raw,secondRow_apply,map_zero,zero_lie,map_zero]
      rfl
    simp [k,price,hh]
  apply (power_on_letter C W v x lc (w := k (f.e l)) false).mp
  refine Kappa.improve_auto hz W.H v tr hi hj ?_ ?_ ?_ ?_ (fun _ => zero _) ?_
    ((power_on_letter C W v x lc (w := g (reader V p (A.ref Y))) false).mpr ray)
    ((power_on_letter C W v x lc (w := k (f.e l)) false).mpr (raw l).1)
    ?_ W.substitution
  · intro j
    apply (power_on_letter C W v x lc (w := g (reading f j)) false).mpr
    have hj : 0 ≤ (f.w j:ℝ) := Rat.cast_nonneg.mpr (by linarith [(f.bounds j).1])
    exact power_derived C (b.exp_mem C) hY hj (powers.ordinary j)
  · intro j
    apply (power_on_letter C W v x lc (w := g (reading f j)) true).mpr
    exact powers.flows j X.val X.property (f.w l) (f.bounds l) (by
      change V.p (avg θ (x true)) ∈ _
      rw [hi]
      exact f.in_layer rfl)
  · intro j
    apply (power_on_letter C W v x lc (w := g j) false).mpr
    exact power_derived C (b.exp_mem C) hY zero_le_one ((bounds.length j).intrinsic
      (C := C) (b.exp_mem C) zero_le_one (fun Z _ => bounds.raw j Z))
  · intro j
    exact (power_on_letter C W v x lc (w := g j) true).mpr (bounds.raw j _)
  · intro j r hr
    exact (power_on_letter C W v x lc (w := k (f.e j)) false).mpr (κ j r hr)
  intro ε hε
  simp only [W.letter C lc v x]
  exact (raw l).2 ε hε

end QINilpotent.PaperI.Loops
