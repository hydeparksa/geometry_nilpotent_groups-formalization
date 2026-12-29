module

public import QINilpotent.PaperII.Face.Normaliser

/-! Choose a regular direction preserving all strict root signs.
A leading weight can be chosen even if the maximum is attained by
several homology weights. -/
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

theorem perturb (t : Torus G T) (hg : ClosedGroup G) (Y : T) :
    ∃ D : T, Regular G D ∧ Refines G Y D := by
  obtain ⟨Z,hZ,_⟩ := t.generic hg (Set.finite_empty)
  have f : (roots G T).Finite := (t.finite_adjoint hg).subset (fun _ m => m.1)
  have d : ∀ᶠ u : ℝ in 𝓝 0, ∀ α ∈ roots G T,
      α Y ≠ 0 → 0 < α Y * α (Y + u • Z) := by
    refine (eventually_all_finite f).mpr fun α _ => ?_
    by_cases h : α Y = 0
    · exact .of_forall fun _ n => (n h).elim
    have c : Continuous (fun u : ℝ => α Y * (α Y + u * α Z)) := by fun_prop
    have g := (c.tendsto 0).eventually (lt_mem_nhds (by
      simpa using mul_self_pos.mpr h : 0 < α Y * (α Y + 0*α Z)))
    filter_upwards [g] with u hu
    intro _
    rwa [map_add,map_smul,smul_eq_mul]
  obtain ⟨u,b,p⟩ := ((d.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    self_mem_nhdsWithin).exists
  refine ⟨Y + u • Z,?_,?_⟩
  · intro α m
    by_cases z : α Y = 0
    · rw [map_add,z,zero_add,map_smul,smul_eq_mul]
      exact mul_ne_zero (show 0 < u from p).ne' (hZ α m)
    exact right_ne_zero_of_mul (b α m z).ne'
  · intro α m h
    by_contra! a
    exact (mul_neg_of_neg_of_pos a h).not_ge (b α m a.ne).le

end QINilpotent.PaperII.Face
