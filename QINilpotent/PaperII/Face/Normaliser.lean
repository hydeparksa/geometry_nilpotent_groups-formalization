module

public import QINilpotent.PaperII.Face.Interior

/-! The normaliser cannot move a letter off the smallest face
while preserving the leading weight. -/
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

theorem twist_occurs (k : Normalises G T A) (m : μ ∈ hWeights T) :
    k.twist μ ∈ hWeights T := by
  obtain ⟨x,hx,h⟩ := mem_weights.mp m
  have n : ‖A x‖ ≠ 0 := (orthogonal_norm (mem_K.mp k.orthogonal).2 x).symm ▸
    norm_ne_zero_iff.mpr h
  exact mem_weights.mpr ⟨A x,k.horizontal hx,norm_ne_zero_iff.mp n⟩

theorem on_face (f : Exposes D r S) (v : ν D = (j:ℝ)*r) (g : InteriorWeight S j ν)
    (k : Normalises G T A) (a : k.twist ν = ν) (m : μ ∈ S) : k.twist μ ∈ S := by
  have b : ∀ χ ∈ S, χ (k.onT.symm D) ≤ r :=
    fun χ h => f.bound _ (twist_occurs k (f.subset h))
  apply (f.on_face _ (twist_occurs k (f.subset m))).mpr
  change μ (k.onT.symm D) = r
  by_contra x
  have d := g _ _ b ⟨μ,m,lt_of_le_of_ne (b μ m) x⟩
  change k.twist ν D < (j:ℝ)*r at d
  rw [a,v] at d
  exact (lt_irrefl _ d)

theorem protects (G : Subgroup (V ≃ₗ[ℝ] V)) (f : Exposes D r S)
    (v : ν D = (j:ℝ)*r) (g : InteriorWeight S j ν) : Protects G ν (faceSpace S) := by
  intro A k a y hy
  refine face_induction (motive:=fun z => A z ∈ faceSpace S) hy ?_ ?_ ?_
  · intro μ m z hz
    exact in_face (on_face f v g k a m) (k.horizontal hz)
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro z w hz hw
    rw [map_add]
    exact Submodule.add_mem _ hz hw

end QINilpotent.PaperII.Face
