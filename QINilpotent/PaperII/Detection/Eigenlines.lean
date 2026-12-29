module

public import QINilpotent.PaperII.Detection.Span

/-! An operator preserving each compact orbit line commutes with
the infinitesimal action on the span. Near a given point the other
eigenspaces can all be excluded at once. -/
@[expose] public section
namespace QINilpotent.PaperII.Detection
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {ρ : Rep G W} {v w : W} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ}
    {u z : W}
    {ℓ : Dual ℝ W} {L : Submodule ℝ W} {S : W →L[ℝ] W}

omit [FiniteDimensional ℝ W] in
noncomputable def off (v : W) : (W →L[ℝ] W) →ₗ[ℝ] W :=
  let e := (ContinuousLinearMap.apply ℝ W v).toLinearMap
  e - (((innerSL ℝ v).toLinearMap.comp e).smulRight v)

omit [FiniteDimensional ℝ W] in
theorem off_apply (v : W) (S : W →L[ℝ] W) : off v S = S v - ⟪v,S v⟫ • v := rfl

theorem derivative_eigenvector {f : ℝ → W} (d : HasDerivAt f z 0)
    (a : ∀ t, f t ≠ 0) (e : ∀ t, ∃ r : ℝ, S (f t) = r • f t)
    {r : ℝ} (m : S (f 0) = r • f 0) : S z = r • z := by
  let T : Module.End ℝ W := S.toLinearMap
  let E := Module.End.eigenspace T
  have u : ∀ᶠ t in 𝓝 (0:ℝ), ∀ s ∈ {s | T.HasEigenvalue s}, s ≠ r → f t ∉ E s := by
    refine (eventually_all_finite T.finite_hasEigenvalue).mpr fun s _ => ?_
    by_cases b : s = r
    · exact .of_forall fun _ h => (h b).elim
    have q : f 0 ∉ E s := by
      intro c
      exact b (smul_left_injective ℝ (a 0) ((Module.End.mem_eigenspace_iff.mp c).symm.trans m))
    filter_upwards [d.continuousAt.eventually ((E s).isClosed_of_finiteDimensional.isOpen_compl.eventually_mem q)]
      with t h using fun _ => h
  suffices z ∈ E r from Module.End.mem_eigenspace_iff.mp this
  apply deriv_mem d
  filter_upwards [u] with t h
  obtain ⟨s,c⟩ := e t
  have g : f t ∈ E s := Module.End.mem_eigenspace_iff.mpr c
  have j : T.HasEigenvalue s := Module.End.hasEigenvalue_of_hasEigenvector ⟨g,a _⟩
  have b : s = r := by_contra fun b => h s j b g
  exact b ▸ g

theorem Witness.commutes (h : Witness ρ H v ℓ) (hg : ClosedGroup G)
    (x : X ∈ alg G) (f : ∀ z ∈ compactOrbit ρ G v, off z S = 0)
    (a : w ∈ compactOrbit ρ G v) : br S (ρ.d X) w = 0 := by
  have q (z) (m : z ∈ compactOrbit ρ G v) : S z = ⟪z,S z⟫ • z :=
    sub_eq_zero.mp (f _ m)
  have n : w ≠ 0 := norm_ne_zero_iff.mp (by rw [h.norm a]; exact one_ne_zero)
  have d : S (ρ.d X w) = ⟪w,S w⟫ • ρ.d X w := by
    refine derivative_eigenvector (vector_deriv ρ X w) (fun s => ρ.nonzero (hg.line x _) n) ?_ ?_
    · intro s
      obtain ⟨z,m,e⟩ := h.image a (hg.line x s)
      refine ⟨⟪z,S z⟫,?_⟩
      rw [e,map_smul,smul_comm]
      conv_lhs => rw [q _ m]
    · rw [flow_unit,ρ.one]; exact q _ a
  change S (ρ.d X w) - ρ.d X (S w) = 0
  rw [q _ a,map_smul,d,sub_self]

end QINilpotent.PaperII.Detection
