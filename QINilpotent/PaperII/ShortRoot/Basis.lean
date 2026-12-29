module

public import QINilpotent.PaperII.ShortRoot.Bands

/-! The adjoint coroot is symmetric on the full lowering algebra. Its eigenvectors are root vectors, since the orthogonal torus acts trivially. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul RankOne

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}


namespace Parameters
variable (d : Parameters M D α U)

include d in
theorem torus_zero (A : T) : A.val ∈ rootSpace M T 0 :=
  mem_neutral.mpr ⟨d.torus.le A.property,fun _ h => d.torus.comm A.property h⟩

theorem symmetric (A : T) : (d.ad A.val).IsSymmetric := by
  intro u v
  rw [← d.inner,← d.inner u,d.lower_ad (d.torus_zero A),d.lower_ad (d.torus_zero A),
    frob_br,d.torus.sym A.property]

theorem root_eigen {s : ℝ} (t : d.ad (coroot α).val u = s • u) :
    d.lower u ∈ rootSpace M T ((s/2) • α) := by
  have e := congrArg d.lower t
  rw [d.lower_ad (d.torus_zero _),map_smul] at e
  refine ⟨d.alg_mem _,fun H => ?_⟩
  have q : α (H - (α H/2) • coroot α) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,coroot_value d.ne]
    ring
  have a := d.vanish (d.member u) _ q
  rw [Submodule.coe_sub,Submodule.coe_smul_of_tower,map_sub br,LinearMap.sub_apply,
    map_smul br,LinearMap.smul_apply,e,smul_smul,sub_eq_zero] at a
  rw [a,LinearMap.smul_apply,smul_eq_mul]
  congr 1
  ring

theorem height {s : ℝ} (p : u ≠ 0) (t : d.ad (coroot α).val u = s • u) :
    ∃ n : ℕ, 0 < n ∧ u ∈ d.band n := by
  have a := d.root_eigen t
  have nz : d.lower u ≠ 0 := fun h => p (d.injective (h.trans (map_zero d.lower).symm))
  have b := d.torus.raising_sign a nz (d.member u)
  have f : -((s/2) • α) ∈ positive M D :=
    ⟨by rwa [map_neg] at b,mem_adjointWeights.mpr ⟨_,by rwa [neg_neg],nz⟩⟩
  obtain ⟨n,h,q⟩ := multiple d.toChamber d.single f
  exact ⟨n,h,by rwa [d.mem_band,← q,neg_neg]⟩

theorem basis [FiniteDimensional ℝ U] :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ U)) ℝ U) (r : Fin (finrank ℝ U) → ℕ),
      ∀ i, 0 < r i ∧ b i ∈ d.band (r i) := by
  let a := d.symmetric (coroot α)
  let b := a.eigenvectorBasis rfl
  have e (i) := d.height (b.orthonormal.ne_zero i) (a.apply_eigenvectorBasis rfl i)
  choose r h using e
  exact ⟨b,r,h⟩

end Parameters

end QINilpotent.PaperII.Short
