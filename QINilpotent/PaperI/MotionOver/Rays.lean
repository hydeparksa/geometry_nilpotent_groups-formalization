module

public import QINilpotent.PaperI.MotionOver.Restriction

/-! Passing the residual upper bounds and the qualitative little-o estimate to the actual motion. -/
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

include row

omit [LieModule.IsNilpotent H H] [FiniteDimensional ℝ U] in
theorem motion_size (hx : X ∈ FirstMap.inner (avg ψ) N) :
    moments (fun t : ℝ => m.row f (e.exp (t • X))) =
      fun t => errorSize V f e S ψ (e.exp (t • X)) := by
  funext t p
  have ht := (b.exp_mem C _).mpr ((FirstMap.inner (avg ψ) N).smul_mem t hx)
  change size p (m.row f _) = _
  rw [row _ ht]
  rfl

omit [LieModule.IsNilpotent H H] [FiniteDimensional ℝ U] in
theorem motion_mod (hx : X ∈ FirstMap.over (avg ψ) V A) (ha : 0 ≤ a)
    (power : ModPower (b.DOver V C A) (fun l => errorSize V l e S ψ) M a) :
    ModCost μ a M (fun t => m.f (e.exp (t • X))) := by
  intro l hl
  have hp := PowerOn.ray (C.exp_mem (b.over_closed V A)) hx ha
    (power l ((Submodule.mem_dualAnnihilator _).mpr hl))
  refine FieldCost.of_vector (v := fun t => m.row l (e.exp (t • X)))
    (fun t => m.row_all _ _) ?_ (fun _ => m.row_ae _ _)
  rw [motion_size V C b T₀ l m row hx.1]
  obtain ⟨K,hK,hh⟩ := hp
  exact ⟨K,hK,fun r hr => hh r hr r (by rw [abs_of_pos (by linarith : 0 < r)])⟩

include hS law h hn V hP R strong T₀ mom

theorem motion_little (hx : X ∈ FirstMap.inner (avg ψ) N) :
    Little (moments (fun t : ℝ => m.row f (e.exp (t • X)))) := by
  rw [motion_size V C b T₀ f m row hx]
  have he (t : ℝ) : R.c (eta V.p ψ) S (e.exp (t • X)) f =
      Scalar.integral e S ((eta V.p ψ).flip f) (e.exp (t • X)) :=
    R.on_row _ (h.inner_row hS law hn V (by
      rw [e.exp.symm_apply_apply]
      exact (FirstMap.inner (avg ψ) N).smul_mem t hx) f)
  have hl := error_little hS law h hn V hP R strong C b T₀ f mom hx
  simp_rw [he] at hl
  exact hl

end QINilpotent.PaperI.Scaling
