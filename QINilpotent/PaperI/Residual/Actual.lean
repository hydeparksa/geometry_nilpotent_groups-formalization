module

public import QINilpotent.PaperI.Residual.Chain

/-! The residual map and outer fixed space of the attained first layer. -/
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

noncomputable def residual (S : Action G (Hilbert μ)) (ψ : L →ₗ[ℝ] Values H (Hilbert μ))
    (V : Piece N (second N) U) (C : CentralFiltration e c) (b : FirstMap e (avg ψ) N)
    (B : Submodule ℝ U) : Submodule ℝ U :=
  remaining (b.DOver V C B) (fun f => errorSize V f e S ψ)

noncomputable def fixedLayer (A : L →ₗ[ℝ] H) (V : Piece N (second N) U) :=
  ⨅ X : L, LinearMap.ker (V.act A X)

noncomputable def actionRange (A : L →ₗ[ℝ] H) (V : Piece N (second N) U) :=
  ⨆ X : L, LinearMap.range (V.act A X)

omit [LieModule.IsNilpotent H H] [FiniteDimensional ℝ U] in
theorem residual_mono : Monotone (residual S ψ V C b) :=
  fun _ _ le => remaining_mono (b.mono V C le)

omit [LieModule.IsNilpotent H H] [FiniteDimensional ℝ U] in
theorem residual_top :
    residual S ψ V C b ⊤ = remaining (b.D C) (fun l => errorSize V l e S ψ) := by
  rw [residual,b.top]

include hS law h hn V R strong T₀ mom

theorem error_rows : RowSize (b.D C) (fun l => errorSize V l e S ψ) := by
  let F (g : G) := R.forward strong (eta V.p ψ) g
  have he (f : Dual ℝ U) (g : G) (hg : g ∈ b.D C) (p : ℝ≥0∞) :
      errorSize V f e S ψ g p = size p (F g f) := by
    change _ = size p (R.c _ _ g f)
    rw [(h.inner_restriction hS law hn V R C b _ hg f).1]; rfl
  refine ⟨fun g hg p _ _ => ?_,fun f l g hg p hp ht => ?_,fun t f g hg p _ _ => ?_⟩
  · rw [he _ _ hg,map_zero,zero]
  · rw [he _ _ hg,he f _ hg,he l _ hg,map_add]
    exact size_add (forward_all R T₀ strong mom g f) (le_trans (by norm_num) hp) ht _
  · rw [he _ _ hg,he f _ hg,map_smul,size_smul]

theorem residual_least (B W : Submodule ℝ U) :
    ModGain (b.DOver V C B) (fun l => errorSize V l e S ψ) W ↔ residual S ψ V C b B ≤ W := by
  have le : b.DOver V C B ≤ b.D C := fun _ h => h.1
  exact ((error_rows hS law h hn V R strong C b T₀ mom).restrict le).least

end QINilpotent.PaperI.Scaling
