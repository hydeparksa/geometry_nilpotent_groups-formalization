module

public import QINilpotent.PaperII.FiveFaces.Five

/-! The integral functional on multidegrees used to select the positive factors of a volume. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Cut



structure Ramp (ι : Type*) where
  slope : ℕ
  height : ι → ℕ

namespace Ramp
variable {ι : Type*} [Fintype ι] (p : Ramp ι)

def score (a : Option ι → ℤ) := (p.slope:ℤ)*a none - ∑ j, (p.height j:ℤ)*a (some j)

theorem score_up (a : Option ι → ℤ) (o : ι) [DecidableEq ι] :
    p.score (a - Serre.unit (some o)) = p.score a + p.height o := by
  simp [score,Serre.unit,mul_sub,Finset.sum_sub_distrib,Pi.single_apply,mul_ite]
  ring

end Ramp

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {C : Chain L n} {N : Submodule ℝ L}
    {ι : Type*} [DecidableEq ι] [Fintype ι] {d : Listing (fullGroup H.horizontal) Y μ ι}
    {a₀ : Option ι → ℤ} {m : Model H W}
    {r₁ r₂ : List ι} {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}
    {p : Ramp ι} {F₀ : Finset (Option ι → ℤ)}

namespace Listing
variable (d : Listing (fullGroup H.horizontal) Y μ ι) (p : Ramp ι)

noncomputable def axis : T := ∑ j, (p.height j:ℝ) • d.dual j

omit [DecidableEq ι] in
theorem on_axis (a : Option ι → ℤ) :
    (p.score a:ℝ) = (a none:ℝ) * (p.slope - μ (d.axis p)) + d.character a (d.axis p) := by
  rw [character,LinearMap.sub_apply,LinearMap.smul_apply]
  simp only [axis,Ramp.score,
    map_sum,map_smul,loss_dual,smul_eq_mul]
  push_cast
  ring

noncomputable def cut := extend H (shift μ p.slope (d.axis p))

noncomputable abbrev plus := positiveSpace (d.cut p) (leafSpace e i d.face)

noncomputable abbrev zeroBand := neutralSpace (d.cut p) (leafSpace e i d.face)

omit [DecidableEq ι] in
theorem realises : ∃ a : V ≃ₗ[ℝ] V, Realises H a (d.cut p) := by
  have v := d.closed.line (d.torus.le (d.axis p).property) 1
  have g : shift μ p.slope (d.axis p) ∈ operators (fullGroup H.horizontal) := by
    rw [shift,← one_mul (flow _ _),← smul_mul_assoc]
    exact operators_mul (scalar_blocks H _ (Real.exp_pos _)) v
  obtain ⟨a,ma,t⟩ := g
  exact ⟨a,by rw [cut,← t]; exact extend_realises H ma⟩

end Listing

end QINilpotent.PaperII.Higher
