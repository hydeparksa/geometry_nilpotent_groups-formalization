module

public import QINilpotent.PaperI.CycleNormal.Contract

/-! The area on a cycle is an actual scalar square-integrable field, determined by its pointwise formula. -/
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
    [FiniteDimensional ℝ W] {V : Piece N (second N) U} (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)
variable {f : Dual ℝ H} {n : ℕ}
namespace Diagonal
variable (D : Diagonal V f n)

noncomputable def area (i : Fin n) (a b : L) : Hilbert μ :=
  h.quad hS law a b (D.row i)

omit [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L] [FiniteDimensional ℝ U] in
include hn in
theorem area_real (i : Fin n) (a b : L) :
    let ξ := eta V.p ψ
    ∀ᵐ ω ∂μ, D.area hS law h i a b ω =
      ξ a (D.x i) ω * ξ b (D.y i) ω - ξ b (D.x i) ω * ξ a (D.y i) ω := by
  intro ξ
  filter_upwards [h.quad_real hS law a b (D.row i),hn a,hn b,
    rep_real (fluct (ψ a)) ((D.x i).comp V.p),rep_real (fluct (ψ a)) ((D.y i).comp V.p),
    rep_real (fluct (ψ b)) ((D.x i).comp V.p),rep_real (fluct (ψ b)) ((D.y i).comp V.p)]
    with ω hr ha hb hx hy kx ky
  unfold area
  rw [hr,D.row_eval i ha hb]
  exact congrArg₂ (· - ·) (congrArg₂ (· * ·) hx.symm ky.symm) (congrArg₂ (· * ·) kx.symm hy.symm)

theorem omega_eval (j : ℕ) (a b : L) :
    f (h.omega hS law hn V hP j a b) =
      ∑ i, ⟪h.prim hS law hn V hP j (D.x i),D.area hS law h i a b⟫ :=
  D.contract _ ((hn a).bracket_mem (hn b) (h.quad_real hS law a b))

theorem omega_chain (j : ℕ) (z : Chains L) :
    f (read (h.omega hS law hn V hP j) z) =
      ∑ i, ⟪h.prim hS law hn V hP j (D.x i),read (D.area hS law h i) z⟫ := by
  simp only [read_apply,map_sum,map_smul,smul_eq_mul,D.omega_eval hS law h hn hP,
    Finset.mul_sum,inner_sum,real_inner_smul_right]
  exact Finset.sum_comm

end Diagonal

end QINilpotent.PaperI.Mark
