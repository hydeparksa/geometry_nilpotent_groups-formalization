module

public import QINilpotent.PaperI.TransportMarked.Lists

/-! The powers of §9 and the trace conclusion of §11 now imply all the transport conclusions for a marked level. The strict comparison of §10 supplies the two interior powers. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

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

include Q C h mom hc

theorem marked_transport :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_read : Reading I p (avg θ))
      (_minimal : Minimal e S (V.act (avg θ)) (eta V.p θ))
      (frame : Flag.Frame (tensor V p) ι),
      let b := h.firstMap D C I hn
      let T := tensor V p
      let m₀ := V.p.comp (avg θ)
      let N := FirstMap.inner (avg θ) I
      let ρ := V.act (avg θ)
      let f := scalar e S (eta V.p θ)
      GroupPowers e N m₀ frame (rowSize f) (b.D C) (b.DOver V C T.first) →
      TraceBounds T ρ N m₀ S (b.DOver V C) f →
      Outcome e S N m₀ T ρ (b.D C) (b.DOver V C T.first) (b.DOver V C (radical T)) f := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p read minimal frame b T m₀ N ρ f powers trace
  have lists := marked_lists Q C h mom I V hn p read.kill
  have short := marked_short D C h mom I V hn p read minimal
  have bounds := inner_bounds (D := D) C h mom I V hn
  have strict := Loops.strict Q C h mom hc I V hn p read.kill frame powers
  have sub : b.DOver V C T.first ≤ b.D C := fun _ hx => hx.1
  have left := prices_height _ _ _ (by norm_num) (initial_whole powers bounds.rows)
  have right := prices_height _ _ _ (by norm_num)
    (initial_passive powers (bounds.rows.restrict sub))
  obtain ⟨t,ht,ht'⟩ := exists_between strict.t_lt
  obtain ⟨s,hs,hs'⟩ := exists_between strict.s_lt
  refine lists.transport h.acts.spatial (read.compatible V) short trace (b.exp_mem C)
    (fun B => C.exp_mem (b.over_closed V B)) ?_ bounds.length bounds.rows
    ⟨t,left.nonneg.trans ht.le,ht',left.above ht⟩
    ⟨s,right.nonneg.trans hs.le,hs',right.above hs⟩
  intro x
  obtain ⟨Y,hY⟩ := b.marking_onto V x
  exact ⟨Y,Y.property,hY⟩

end QINilpotent.PaperI.Transport
