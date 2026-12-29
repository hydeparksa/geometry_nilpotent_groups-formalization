module

public import QINilpotent.PaperII.Face.Ray

/-! On the single highest space the class itself is a weight
vector. Its weight is the positive integral multiple of the horizontal
weight dictated by homogeneity. -/
@[expose] public section
namespace QINilpotent.PaperII.Face
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified Retract Detection Coercivity
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {ρ : Rep G W} {v w : W} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ}
    {E F : Submodule ℝ V} {u : W} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ} {Y₀ Z : T} {j : ℕ}

theorem top_leading (t : Torus G T) (D : T) (h : Carried ρ H (hSpace T μ) j u) :
    Leading ρ D ((j:ℝ) • μ) u u := by
  have e : u ∈ weight (ρ.axis T) ((j:ℝ) • μ) := mem_weight_rep.mpr
    fun Y => h.scales (t.le Y.property) fun _ hx => mem_hSpace.mp hx Y
  refine ⟨h.live,e,fun _ _ => rfl,?_⟩
  intro ν w hw a
  exact Rep.orthogonal_weights t (fun eq => a.ne (congrArg (fun z : T →ₗ[ℝ] ℝ => z D) eq.symm)) hw e

theorem top_protects (G : Subgroup (V ≃ₗ[ℝ] V)) (μ : T →ₗ[ℝ] ℝ) (hj : 0 < j) :
    Protects G ((j:ℝ) • μ) (hSpace T μ) := by
  intro k a e
  have g : a.twist μ = μ := by
    apply LinearMap.ext
    intro Y
    have d := LinearMap.congr_fun e Y
    exact mul_left_cancel₀ (by positivity : (j:ℝ) ≠ 0) d
  intro x hx
  exact g ▸ a.horizontal hx

theorem scaled_positive (hj : 0 < j)
    (u : ∃ Z : T, Z.val ∈ derived (alg G) ∧ μ Z ≠ 0) :
    ∃ Z : T, Z.val ∈ derived (alg G) ∧ 0 < ((j:ℝ) • μ) Z := by
  obtain ⟨Z,hZ,p⟩ := u
  rcases p.lt_or_gt with q|q
  · exact ⟨-Z,(derived (alg G)).neg_mem (x:=Z.val) hZ,by
      rw [LinearMap.smul_apply,smul_eq_mul,map_neg]
      exact mul_pos (by positivity) (neg_pos.mpr q)⟩
  · exact ⟨Z,hZ,mul_pos (by positivity : (0:ℝ) < j) q⟩

end QINilpotent.PaperII.Face
