module

public import QINilpotent.PaperII.Centre.Transitive

/-! The finite collection of eigenspaces is permuted by the full group.
When positive scalar matrices are present all weights take value one
on the identity. -/
@[expose] public section
namespace QINilpotent.PaperII.Centre
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

noncomputable def spaces (T : Submodule ℝ (V →L[ℝ] V)) :=
  hSpace T '' hWeights T

theorem SymmetricCentre.finite (z : SymmetricCentre G T) : (spaces T).Finite :=
  z.commuting.finite_horizontal.image _

theorem SymmetricCentre.permutes (z : SymmetricCentre G T) (u : μ ∈ hWeights T)
    (a : V ≃ₗ[ℝ] V) (m : a ∈ G) : (hSpace T μ).map a.toLinearMap ∈ spaces T := by
  obtain ⟨B,h,eq⟩ := z.transport (mem_operators.mpr m) μ
  refine ⟨_,?_,eq.symm⟩
  obtain ⟨x,hx,nx⟩ := mem_weights.mp u
  exact mem_weights.mpr ⟨a x,eq.le (show a x ∈ push (operator a) (hSpace T μ) from ⟨x,hx,rfl⟩),
    (map_ne_zero_iff a a.injective).mpr nx⟩

omit [FiniteDimensional ℝ V] in
theorem space_proper (v : ν ∈ hWeights T) (n : μ ≠ ν) :
    hSpace T μ ≠ ⊤ := by
  obtain ⟨y,hy,ny⟩ := mem_weights.mp v
  intro e
  have m : y ∈ hSpace T μ := e.symm ▸ Submodule.mem_top
  exact n (weight_unique m hy ny)

theorem SymmetricCentre.one (z : SymmetricCentre G T) (s : Scalars G) :
    (1 : V →L[ℝ] V) ∈ T := by
  apply z.mem.mpr
  refine ⟨⟨mem_alg ?_,fun Y _ => ?_⟩,?_⟩
  · intro t
    obtain ⟨a,ma,e⟩ := s (Real.exp t) (Real.exp_pos _)
    refine ⟨a,ma,e.trans ?_⟩
    ext x
    have d := flow_eigen (show (1 : V →L[ℝ] V) x = (1 : ℝ) • x from (one_smul _ _).symm) t
    rw [mul_one] at d
    exact d.symm
  · change 1 * Y - Y * 1 = 0
    rw [one_mul,mul_one,sub_self]
  · simp

omit [FiniteDimensional ℝ V] in
theorem at_one (one : (1 : V →L[ℝ] V) ∈ T) (u : μ ∈ hWeights T) :
    μ ⟨1,one⟩ = 1 := by
  obtain ⟨x,hx,nx⟩ := mem_weights.mp u
  exact smul_left_injective ℝ nx ((mem_hSpace.mp hx ⟨1,one⟩).symm.trans (one_smul _ _).symm)

end QINilpotent.PaperII.Centre
