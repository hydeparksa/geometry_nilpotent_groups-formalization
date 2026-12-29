module

public import QINilpotent.PaperI.MotionOver.Rays

/-! Two arbitrary lifts give strictly sublinear scalar errors in both directions. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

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

variable (R : Parallel e (h.rho hS law hn V).rows) (strong : S.Strong)
variable {c : ℕ} (C : CentralFiltration e c) (b : FirstMap e (avg ψ) N)
    (T₀ : Spatial S) (f : Dual ℝ U) (mom : ∀ a l, PolyMoments μ (eta V.p ψ a l))
variable {B : U →ₗ[ℝ] Dual ℝ U} (m : Motion T₀ (b.D C) B)
    (flows : ∀ X ∈ FirstMap.inner (avg ψ) N, m.Along e X (V.p (avg ψ X)))
    (row : ∀ g ∈ b.D C, ∀ l, m.row l g = Scalar.integral e S ((eta V.p ψ).flip l) g)
    {A A' M M' : Submodule ℝ U} {X Y : L} {a : ℝ}
    (le : A ≤ A')
    (kill : ∀ i ∈ residual S ψ V C b A, ∀ j ∈ A ⊔ residual S ψ V C b A', B i j = 0)

include hS law h hn V hP R strong T₀ mom flows row le kill

theorem pair_rays (hx : X ∈ FirstMap.over (avg ψ) V A)
    (hy : Y ∈ FirstMap.over (avg ψ) V A') :
    Below 1 (fun t : ℝ => errorSize V (B.flip (V.p (avg ψ Y))) e S ψ (e.exp (t • X))) ∧
    Below 1 (fun t : ℝ => errorSize V (B.flip (V.p (avg ψ X))) e S ψ (e.exp (t • Y))) := by
  let _ : Group.IsNilpotent G := Cuts.nilpotent C
  have gains := residual_least hS law h hn V R strong C b T₀ mom
  obtain ⟨r,_,hr,px⟩ := (gains A _).mpr le_rfl
  obtain ⟨s,_,hs,py⟩ := (gains A' _).mpr le_rfl
  let a := max (1/2 : ℝ) (max r s)
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ha' : a < 1 := max_lt (by norm_num) (max_lt hr hs)
  have hx' := motion_mod V C b T₀ m row hx ha.le
    (M := residual S ψ V C b A) (fun l hl => (px l hl).raise
      ((le_max_left _ _).trans (le_max_right _ _)))
  have hy' := motion_mod V C b T₀ m row hy ha.le
    (M := residual S ψ V C b A') (fun l hl => (py l hl).raise
      ((le_max_right _ _).trans (le_max_right _ _)))
  rw [← motion_size V C b T₀ _ m row hx.1,← motion_size V C b T₀ _ m row hy.1]
  exact (flows X hx.1).transport (flows Y hy.1) (residual_mono V C b le)
    (fun i hi j hj => kill i hi j (Submodule.mem_sup_right hj))
    (fun i hi => kill i hi _ (Submodule.mem_sup_left (show V.p (avg ψ X) ∈ A from hx.2))) ha ha' hx' hy'
    (motion_little hS law h hn V hP R strong C b T₀ _ mom m row hx.1)
    (motion_little hS law h hn V hP R strong C b T₀ _ mom m row hy.1)

end QINilpotent.PaperI.Scaling
