module

public import QINilpotent.PaperII.Centre.Central
public import QINilpotent.PaperII.Orbit.Spanning

/-! The positive factor preserves every weight space. Consequently an
orbit missing a particular space would span a proper subspace. -/
@[expose] public section
namespace QINilpotent.PaperII.Centre
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

theorem SymmetricCentre.transport (z : SymmetricCentre G T) (a : A ∈ operators G)
    (μ : T →ₗ[ℝ] ℝ) :
    ∃ B, ∃ h : Normalises G T B, push A (hSpace T μ) = hSpace T (h.twist μ) := by
  obtain ⟨B,hB,X,hX,_,rfl⟩ := polar_right z.polar a
  refine ⟨B,z.normalises hB,?_⟩
  rw [push_mul,push_flow (preserves_neutral (z.neutral hX))]
  exact (z.normalises hB).space μ

theorem SymmetricCentre.transitive (z : SymmetricCentre G T) (irr : Adapted.Irreducible G)
    (u : μ ∈ hWeights T) (v : ν ∈ hWeights T) :
    ∃ A, ∃ h : Normalises G T A, h.twist μ = ν := by
  by_contra! h
  obtain ⟨x,hx,nx⟩ := mem_weights.mp u
  obtain ⟨y,hy,ny⟩ := mem_weights.mp v
  have eq : (hSpace T ν)ᗮ = ⊤ := by
    refine full_span irr nx ?_
    intro A a
    obtain ⟨B,b,f⟩ := z.transport a μ
    have mem : A x ∈ hSpace T (b.twist μ) := f ▸ (show A x ∈ push A (hSpace T μ) from ⟨x,hx,rfl⟩)
    exact z.commuting.orthogonal_spaces (h B b) mem
  have m : y ∈ (hSpace T ν)ᗮ := eq.symm ▸ Submodule.mem_top
  exact ny (inner_self_eq_zero.mp (m y hy))

theorem SymmetricCentre.sphere (z : SymmetricCentre G T) (irr : Adapted.Irreducible G)
    (u : μ ∈ hWeights T) (v : ν ∈ hWeights T) :
    μ (sharp T μ) = ν (sharp T ν) := by
  obtain ⟨A,h,rfl⟩ := z.transitive irr u v
  rw [trace_dual h,h.twist_onT]

theorem SymmetricCentre.strict (z : SymmetricCentre G T) (irr : Adapted.Irreducible G)
    (u : μ ∈ hWeights T) (v : ν ∈ hWeights T) (n : ν ≠ μ) :
    ν (sharp T μ) < μ (sharp T μ) := by
  have p := sharp_pos (sub_ne_zero.mpr n)
  rw [LinearMap.sub_apply,map_sub,map_sub,map_sub,z.sphere irr v u,sharp_symm μ ν] at p
  linarith

end QINilpotent.PaperII.Centre
