module

public import QINilpotent.PaperII.Higher.Stabiliser

/-! Only internal roots can raise a class at the exposing bound. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {b : ℕ} {C : Chain L n} {N : Submodule ℝ L}

def InternalHighest (ρ : Rep M W) (Y : T) (J : Set (T →ₗ[ℝ] ℝ)) (z : W) :=
  ∀ β ∈ positive M Y, β ∈ AddSubmonoid.closure J →
    ∀ X ∈ rootSpace M T β, ρ.d X z = 0

namespace Frame
variable (f : Frame (fullGroup H.horizontal) Y μ x)
include f

theorem raises (a : J ⊆ nodes (fullGroup H.horizontal) Y)
    (l : ξ ∈ AddSubmonoid.closure J) (h : Words e i c σ q)
    {z : classes H q n j}
    (m : z ∈ weight ((representation f.polar h n j).axis T) ((j:ℝ) • μ - ξ))
    (g : InternalHighest (representation f.polar h n j) Y J z)
    (r : X ∈ rootSpace (fullGroup H.horizontal) T β) (p : 0 < β Y) :
    (representation f.polar h n j).d X z = 0 := by
  by_contra v
  have t : X ≠ 0 := by intro w; rw [w,map_zero] at v; exact v rfl
  have b : β ∈ positive (fullGroup H.horizontal) Y :=
    ⟨p,mem_adjointWeights.mpr ⟨X†,f.torus.adj_root f.closed f.polar r,by
      intro w; exact t (by rw [← ContinuousLinearMap.adjoint_adjoint X,w,map_zero])⟩⟩
  obtain ⟨Z,d⟩ := outside f.toChamber a
  have u := Face.weight_bound f.polar h f.torus (f.exposes d)
    (Rep.shift f.torus f.closed r m) v
  rw [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,loss_vanish d.vanish l,
    smul_eq_mul,sub_zero] at u
  have o := d.exact (simple_loss f.toChamber b)
  exact v (g _ b (o.2 (by linarith [o.1])) X r)

theorem ray (a : J ⊆ nodes (fullGroup H.horizontal) Y)
    (l : ξ ∈ AddSubmonoid.closure J) (h : Words e i c σ q)
    {z : classes H q n j} (nz : z ≠ 0)
    (m : z ∈ weight ((representation f.polar h n j).axis T) ((j:ℝ) • μ - ξ))
    (g : InternalHighest (representation f.polar h n j) Y J z) :
    Ray (representation f.polar h n j) Y ((j:ℝ) • μ - ξ) (‖z‖⁻¹ • z) := by
  refine ⟨norm_smul_inv_norm nz,Submodule.smul_mem _ _ m,?_,?_⟩
  · intro X l₁
    rw [map_smul]
    suffices (representation f.polar h n j).d X z = 0 by rw [this,smul_zero]
    induction l₁ using raising_induction with
    | mem β t X r => exact f.raises a l h m g r t
    | zero => rw [map_zero]; rfl
    | add X Z _ _ r s => rw [map_add,add_apply,r,s,zero_add]
  intro X hx
  rw [f.vanishing_skew hx,map_zero]
  rfl

end Frame

end QINilpotent.PaperII.Higher
