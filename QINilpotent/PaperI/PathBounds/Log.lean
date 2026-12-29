module

public import QINilpotent.PaperI.PathGrowth.Uniform

/-! The hypotheses on the intrinsic logarithm at the ends of words. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U W Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z]
    {V : Piece N (second N) U} (T : Piece (second N) (third N) W) {q : H →ₗ[ℝ] Z}
    {C : Submodule ℝ U}
    {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Bisection μ I} {x : I → Ω → H}

structure IntrinsicPath (V : Piece N (second N) U) (D : Bisection μ I) (x : I → Ω → H) :
    Prop where
  mem : ∀ i, ∀ᵐ ω ∂μ, x i ω ∈ N
  law : ∀ i, ∀ᵐ ω ∂μ, ProductAt N (D.before x i ω) (D.after x i ω) (x i ω)
  short : LocalGrowth μ D.size x
  first : Growth μ D.size 1 (fun i ω => V.p (x i ω))

namespace IntrinsicPath
variable (P : IntrinsicPath V D x)
include P

theorem at_cut (i : I) :
    ∀ᵐ ω ∂μ, D.before x i ω ∈ N ∧ D.after x i ω ∈ N ∧
      ProductAt N (D.before x i ω) (D.after x i ω) (x i ω) :=
  (P.mem (D.left i)).and (((D.mp i).quasiMeasurePreserving.ae (P.mem (D.right i))).and (P.law i))

theorem head : Growth μ D.size 1 (fun i ω => head₁ V (x i ω)) := P.first.linear V.s

theorem second_law (i : I) :
    ∀ᵐ ω ∂μ, D.defect (fun j t => read₂ V T (x j t)) i ω = (1/2 : ℝ) •
      beta V T (V.p (D.before x i ω)) (V.p (D.after x i ω)) := by
  filter_upwards [P.at_cut i] with ω h
  obtain ⟨hl,hr,e⟩ := h
  exact (e.two hl hr (read₂ V T) (fun _ => read₂_kill V T)).trans
    (congrArg ((1/2 : ℝ) • ·) (read₂_bracket T V hl hr))

theorem second_growth [FiniteDimensional ℝ U] :
    Growth μ D.size 2 (fun i ω => read₂ V T (x i ω)) := by
  apply D.sew (by norm_num) (P.short.linear _)
  have w := (P.first.before.bilinear P.first.after (beta V T)).scale (1/2)
  exact (w.raise (by norm_num : (1:ℝ) + 1 ≤ 2)).congr fun i => (P.second_law T i).mono
    fun _ e => e.symm

end IntrinsicPath

end QINilpotent.PaperI.Detection
