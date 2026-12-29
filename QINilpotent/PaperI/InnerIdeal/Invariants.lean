module

public import QINilpotent.PaperI.InnerIdeal.Actual

/-! Conditional mean zero along any flow that acts trivially on the row, directly from the cuts. -/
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
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)


include hP in
omit [FiniteDimensional ℝ L] [IsProbabilityMeasure μ] in
theorem off_flow {a : L} {x y : Hilbert μ} (hc : x ∈ (Space.fixed S ⊤).Wᗮ)
    (cut : ∀ j, ∃ p, S.HasD e a p ((P j).P x))
    (fix : ∀ t : ℝ, S.T (e.exp (t • a)) y = y) : ⟪y,x⟫ = 0 := by
  have hh : S.HasD e a y 0 := by
    unfold Action.HasD
    simp_rw [fix]
    exact hasDerivAt_const _ _
  have he (j : ℕ) : ⟪y,(P j).P x⟫ = 0 := by
    obtain ⟨p,hp⟩ := cut j
    rw [real_inner_comm,hp.skew hh,inner_zero_right,neg_zero]
  have ht := (innerSL ℝ y).continuous.continuousAt.tendsto.comp (hP.centred hc)
  exact tendsto_nhds_unique ht (show Tendsto (fun j => ⟪y,(P j).P x⟫) atTop (𝓝 0) by
    simp only [he,tendsto_const_nhds])

include hS law h hn hP

theorem MC.off_row (a : L) (f : Dual ℝ U)
    (ha : ∀ v, f (V.act (avg ψ) a v) = 0) {y : Hilbert μ}
    (fix : ∀ t : ℝ, S.T (e.exp (t • a)) y = y) : ⟪y,eta V.p ψ a f⟫ = 0 := by
  have hz : (h.rho hS law hn V).rows.s a f = 0 := by
    rw [Coeff.row,neg_eq_zero]
    exact LinearMap.ext ha
  apply off_flow hP (eta_centred hS V.p a f) _ fix
  intro j
  refine ⟨h.prim hS law hn V hP j f,?_⟩
  have hh := (h.solves hS law hn V hP j f).2 a
  rwa [Rows.target_apply,hz,map_zero,add_zero] at hh

theorem MC.off_inner {a : L} (ha : a ∈ FirstMap.inner (avg ψ) N) (f : Dual ℝ U)
    {y : Hilbert μ} (fix : ∀ t : ℝ, S.T (e.exp (t • a)) y = y) :
    ⟪y,eta V.p ψ a f⟫ = 0 :=
  off_flow hP (eta_centred hS V.p a f) (fun j => ⟨_,h.inner_deriv hS law hn V hP ha f j⟩) fix

theorem MC.conditional {c : ℕ} (C : CentralFiltration e c) (b : FirstMap e (avg ψ) N)
    {a : L} (ha : a ∈ FirstMap.inner (avg ψ) N) (f : Dual ℝ U) :
    (Space.fixed S (b.D C)).P (eta V.p ψ a f) = 0 := by
  apply Space.kill
  refine (Submodule.mem_orthogonal _ _).mpr fun y hy => ?_
  exact h.off_inner hS law hn V hP ha f fun t => (Space.mem_fixed _ _).mp hy _
    ((b.exp_mem C _).mpr (Submodule.smul_mem _ t ha))

end QINilpotent.PaperI.Mark
