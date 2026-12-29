module

public import QINilpotent.PaperII.PlaneOrbit.Clearing

/-! A local analytic preservation identity holds on the connected matrix group. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume NormedSpace
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}

namespace Data
variable (d : Data M D α U) (h : Summit M D μ x)
variable {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}
variable {F E : Submodule ℝ V} {s t : ℝ}

theorem preserve_analytic {g : (V →L[ℝ] V) → V →L[ℝ] V}
    (m : A ∈ MatrixGroup.principal M) (a : AnalyticOnNhd ℝ g univ)
    (q : ∀ᶠ B in 𝓝 1, B ∈ operators M → g B ∈ preserving E) (j : ClosedGroup M) :
    g A ∈ preserving E := by
  obtain ⟨γ,h,c,r,t⟩ := Generic.path j m
  have lim : Tendsto γ (𝓝 0) (𝓝 1) := c ▸ (h 0 (mem_univ _)).continuousAt
  intro y u
  let f := Eᗮ.starProjection.comp (ContinuousLinearMap.apply ℝ V y)
  have z (B) : f B = 0 ↔ B y ∈ E := by
    change Eᗮ.starProjection (B y) = 0 ↔ _
    rw [Submodule.starProjection_apply_eq_zero_iff,Submodule.orthogonal_orthogonal]
  have s : AnalyticOnNhd ℝ (f ∘ g ∘ γ) univ :=
    fun w k => (f.analyticAt _).comp ((a _ (mem_univ _)).comp (h w k))
  have p : f ∘ g ∘ γ =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [lim.eventually q] with w b
    exact (z _).mpr (b (principal_sub _ (t w)) y u)
  rw [← r,← z]
  exact congrFun (s.eq_of_eventuallyEq (fun _ _ => analyticAt_const) p) 1

theorem exp_undo (X : V →L[ℝ] V) : exp X * exp (-X) = 1 := by
  have t := flow_add X 1 (-1)
  simpa [flow] using t.symm

theorem translated_iff (b : OrthonormalBasis I ℝ U) (m : A ∈ operators M) :
    push A (d.enlarged b x) = d.translated b x u ↔
    exp (d.lower (-u)) * A ∈ preserving (d.enlarged b x) := by
  rw [translated,map_neg]
  constructor
  · intro p
    have r := congrArg (Orbit.push (exp (-d.lower u))) p
    rw [← push_mul,← push_mul,show exp (-d.lower u) * exp (d.lower u) = 1 by
      simpa using exp_undo (-d.lower u),push_one] at r
    exact push_le.mp r.le
  intro p
  have t := push_eq (operators_mul (d.closed.exp_mem
    ((alg M).neg_mem (d.member u).1)) m) p
  have e := congrArg (Orbit.push (exp (d.lower u))) t
  rwa [← push_mul,← mul_assoc,exp_undo,one_mul] at e

end Data

end QINilpotent.PaperII.RankOne
