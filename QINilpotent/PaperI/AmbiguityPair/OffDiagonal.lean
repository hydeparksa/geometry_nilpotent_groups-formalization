module

public import QINilpotent.PaperI.AmbiguityPair.Wedge

/-! Evaluation on an inner flow reduces the whole alternating correction to a single pairing. -/
@[expose] public section
namespace QINilpotent.PaperI.Ambiguity
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak Mark Scaling
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ χ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}
variable (hS : Stationary S) (law : smoothLaw e) (h : MC e S ψ) (hn : Attains N ψ)
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)
variable {f : Dual ℝ H} {n : ℕ} (D : Diagonal V f n) (hc : Central N)
    (i : Fin n) {Y : L} (hy : Y ∈ FirstMap.inner (avg ψ) N)

include hc

omit [FiniteDimensional ℝ H] [LieModule.IsNilpotent H H] [FiniteDimensional ℝ U]
    [FiniteDimensional ℝ W] in
theorem row_kills (z : H) (hz : z ∈ third N) : D.row i z = 0 := by
  rw [Diagonal.row,LinearMap.comp_apply,bracket_apply,hc _ z hz,map_zero]

omit [FiniteDimensional ℝ H] [LieModule.IsNilpotent H H] [FiniteDimensional ℝ U]
    [FiniteDimensional ℝ W] in
theorem on_beta (x y : U) : (D.row i).comp T.s (beta V T x y) =
    D.x i x * D.y i y - D.x i y * D.y i x := by
  rw [LinearMap.comp_apply,beta_apply,T.descend _ (row_kills V D hc i) _
    (LieSubmodule.lie_mem_lie (V.mem x) (V.mem y)),D.row_eval _ (V.mem x) (V.mem y),V.inv,V.inv]

include hy in
omit [FiniteDimensional ℝ W] in
theorem offdiag (j : ℕ) :
    (D.row i).comp T.s (h.correction hS law hn V T hP j Y) =
      ⟪h.prim hS law hn V hP j (D.x i),eta V.p ψ Y (D.y i)⟫ := by
  have dx := h.inner_deriv hS law hn V hP hy (D.x i) j
  have dy := h.inner_deriv hS law hn V hP hy (D.y i) j
  have he := dx.skew dy
  rw [real_inner_comm] at he
  rw [MC.correction,K_apply,map_smul,wedge _ _ _ _ (on_beta V T D hc i),
    cut_apply,cut_apply,he,← (P j).symm,(P j).eq (h.solves hS law hn V hP j (D.x i)).1,
    smul_eq_mul]
  ring

end QINilpotent.PaperI.Ambiguity
