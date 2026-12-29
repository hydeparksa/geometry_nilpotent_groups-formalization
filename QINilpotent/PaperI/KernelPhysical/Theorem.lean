module

public import QINilpotent.PaperI.KernelList.One

/-! Paper I §15, th:common for the first kernels. Redundant letters let us
retain a designated line and every square along with a basis of the sum.
No differentiable choice of diagonal coordinates enters the proof. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Kernels
open Cuts Mark Detection Scaling Areas Transfer Powers Traces Transport Geometry Ordered Loops
open scoped Classical
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {B : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D) {c : ℕ} (C : CentralFiltration e c)
    (h : B.Marked e S θ) (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

    [FiniteDimensional ℝ Z]

include Q C h mom

set_option maxHeartbeats 600000 in
theorem kernel_equal :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (hn : Attains I θ)
      (p : M →ₗ[ℝ] Z) (_kill : ∀ a ∈ fourth I, p a = 0),
    let T := tensor V p
    let b := h.firstMap D C I hn
    let f := fun l => Scalar.integral e S ((eta V.p θ).flip l)
    (∀ q ≠ 0, Inputs (slice T q) e S (FirstMap.inner (avg θ) I)
      (V.p.comp (avg θ)) (b.D C) (b.DOver V C (slice T q).first) f) →
    ∀ q, Maximal T q → (slice T q).first = T.first := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p kill T b f supplied q hq
  refine common_of_total T ?_ hq
  intro l hl
  by_cases zero : l = 0
  · intro x _
    apply (slice T l).mem_first.mpr
    intro y z
    rw [slice_eval,zero,LinearMap.zero_apply]
  obtain ⟨n,⟨A⟩⟩ := (supplied l zero).diagonal
  obtain ⟨d₀,hd,ex⟩ := (supplied l zero).line
  have sub : (slice T l).first ≤ total T := by
    rw [slice_ker]
    exact hl.ker_le
  obtain ⟨α,_,a,r,y,span,square,line⟩ := marks A (total T) sub hd
  let P := V.p.comp (avg θ)
  let N := FirstMap.inner (avg θ) I
  choose Y hY using b.marking_onto V
  let X : α → L := fun j => (Y (a j)).val
  have hx (j : α) : X j ∈ N := (Y _).property
  have hP (j : α) : P (X j) = a j := hY _
  have cov : Submodule.span ℝ (range (P ∘ X)) = total T := by
    rw [show P ∘ X = a from funext hP,span]
  have sq (j : Fin n) : P (X (r j)) = A.s j := (hP _).trans (square j)
  rw [← line,← hP y] at ex
  let k := c + m + 1
  let W := Geometry.Free.model (α → ℝ) (show 0 < k by unfold k; omega)
  let v := Ordered.Data.basis α
  have lc : c ≤ k := by unfold k; omega
  have lm : m ≤ k := by unfold k; omega
  obtain ⟨R⟩ := free_shared Q C h mom W v X lc lm I V hn p kill hx
  have base := inner_bounds (D := D) C h mom I V hn
  exact one_list (f := f) (P := P) T C (b.DOver V C) (b.exp_mem C)
    (fun B => C.exp_mem (b.over_closed V B)) base.raw supplied W v X lc hx cov
    zero A r sq y ex R

end Kernels

end QINilpotent.PaperI
