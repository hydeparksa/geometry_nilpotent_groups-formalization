module

public import QINilpotent.PaperI.MarkPiece.Include

/-! Projecting the quadratic term to the second intrinsic layer under almost sure ideal constraints. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}
variable (hS : Stationary S) (law : smoothLaw e) (h : MC e S ψ) (hn : Attains N ψ)
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (V : Piece N (second N) U) (T : Piece (second N) (third N) W)

theorem beta_real {p q r : Values H (Hilbert μ)} (hp : Within N p) (hq : Within N q)
    (hr : Realises r (fun ω => ⁅rep p ω,rep q ω⁆)) :
    T.p (mean μ r) = pair (beta V T) (push V.p p) (push V.p q) := by
  rw [← mean_push]
  apply Realises.bilinear
  apply (hr.push T.p).congr
  have he (x : Values H (Hilbert μ)) :=
    (rep_real (push V.p x)).unique ((rep_real x).push V.p)
  filter_upwards [hp,hq,he p,he q] with ω hx hy ha hb
  rw [ha,hb,beta_proj V T hx hy]

include hS law h hn

theorem MC.curv_beta (a b : L) :
    T.p (avg ψ (e.ad a b) - ⁅avg ψ a,avg ψ b⁆) =
      pair (beta V T) (eta V.p ψ a) (eta V.p ψ b) := by
  obtain ⟨r,hr,-⟩ := h.centred hS law a b
  simp only [LinearMap.comp_apply] at hr
  rw [h.curvature hS law,← Realises.bilinear (bracket H) hr]
  exact beta_real V T (hn a) (hn b) hr

theorem MC.into_beta {B : Type*} [LieRing B] [LieAlgebra ℝ B] (q : H →ₗ⁅ℝ⁆ B)
    (hq : ∀ x ∈ third N, q x = 0) (a b : L) :
    q (avg ψ (e.ad a b)) - ⁅q (avg ψ a),q (avg ψ b)⁆ =
      into T q (pair (beta V T) (eta V.p ψ a) (eta V.p ψ b)) := by
  rw [← h.curv_beta hS law hn V T,into_proj T q hq _ (h.in_second hS law hn a b),
    map_sub,q.map_lie]

end QINilpotent.PaperI.Mark
