module

public import QINilpotent.PaperII.Centre.Lines

/-! If the derived algebra contains no symmetric direction then each
positive polar factor is the exponential of a symmetric central element. -/
@[expose] public section
namespace QINilpotent.PaperII.CompactCase
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Centre
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

def CompactDerived (G : Subgroup (V ≃ₗ[ℝ] V)) : Prop :=
  derived (alg G) ⊓ symmetric V = ⊥

theorem central (z : SymmetricCentre G T) (h : CompactDerived G)
    (u : X ∈ alg G) (s : X† = X) : X ∈ T := by
  let st := stable_alg z.closed z.polar
  obtain ⟨A,a,B,b,e⟩ := centre_parts (closed_alg z.closed) st u
  have d : B+B† = 0 := by
    rw [← Submodule.mem_bot (R := ℝ),← show derived (alg G) ⊓ symmetric V = ⊥ from h]
    refine ⟨Submodule.add_mem _ b (st.derived_stable b),?_⟩
    change (B+B†)† = B+B†
    rw [map_add,ContinuousLinearMap.adjoint_adjoint,add_comm]
  have t : X+X = A+A† := by
    calc
      _ = (A+B)+(A+B)† := by rw [e,s]
      _ = _ := by rw [map_add,add_add_add_comm,d,add_zero]
  rw [z.eq]
  exact ⟨show X ∈ centre (alg G) by
    have m := (centre (alg G)).smul_mem (2:ℝ)⁻¹
      ((centre (alg G)).add_mem a (centre_stable st a))
    rwa [← t,← two_smul ℝ X,inv_smul_smul₀ (by norm_num)] at m,s⟩

theorem scaled (z : SymmetricCentre G T) (h : CompactDerived G)
    (one : ∀ X ∈ T, ∃ r : ℝ, X = r • 1) (m : a ∈ G) :
    ∃ b ∈ K G, ∃ s : ℝ, 0 < s ∧ ∀ x, a x = s • b x := by
  obtain ⟨_,⟨b,hb,rfl⟩,X,hX,k,e⟩ := polar_right z.polar (mem_operators.mpr m)
  obtain ⟨r,rfl⟩ := one X (central z h hX k)
  refine ⟨b,hb,Real.exp (1/2*r),Real.exp_pos _,?_⟩
  intro x
  change operator a x = _ • operator b x
  rw [e]
  change operator b (flow (r • 1) (1/2) x) = _
  rw [flow_eigen (show (r • (1 : V →L[ℝ] V)) x = r • x from rfl),
    map_smul]

end QINilpotent.PaperII.CompactCase
