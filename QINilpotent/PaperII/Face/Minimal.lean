module

public import QINilpotent.PaperII.Face.Bound

/-! Shrink the exposed set of letters to a minimal one of
dimension at least two. Tilting the exposing functional selects any
further exposed subset, including an empty one. -/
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

structure Smallest (S : Set (T →ₗ[ℝ] ℝ)) : Prop where
  large : 2 ≤ finrank ℝ (faceSpace S)
  small : ∀ ⦃R : Set (T →ₗ[ℝ] ℝ)⦄, R ⊂ S → ∀ ⦃D r⦄, Exposes D r R →
    finrank ℝ (faceSpace R) ≤ 1

theorem shrink (t : Torus G T) (f : Exposes D r S) (d : 2 ≤ finrank ℝ (faceSpace S)) :
    ∃ R ⊆ S, Smallest R ∧ ∃ (Y : T) (s : ℝ), Exposes Y s R := by
  let B := {R : Set (T →ₗ[ℝ] ℝ) | R ⊆ S ∧ 2 ≤ finrank ℝ (faceSpace R) ∧
    ∃ (Y : T) (s : ℝ), Exposes Y s R}
  have k : B.Finite :=
    (t.finite_horizontal.subset f.subset).finite_subsets.subset (fun _ m => m.1)
  obtain ⟨R,⟨a,b,c⟩,m⟩ := k.exists_minimal ⟨S,Subset.rfl,d,D,r,f⟩
  refine ⟨R,a,⟨b,?_⟩,c⟩
  intro F h Y s g
  by_contra! p
  exact h.2 (m ⟨h.1.trans a,p,Y,s,g⟩ h.1)

theorem tilt (t : Torus G T) (f : Exposes D r S) (Z : T) (s : ℝ)
    (b : ∀ μ ∈ S, μ Z ≤ s) :
    ∃ u : ℝ, 0 < u ∧ Exposes (D + u • Z) (r + u*s) {μ ∈ S | μ Z = s} := by
  have g : ∀ᶠ u : ℝ in 𝓝 0, ∀ μ ∈ hWeights T, μ ∉ S → μ D + u*μ Z < r + u*s := by
    refine (eventually_all_finite t.finite_horizontal).mpr fun μ m => ?_
    by_cases h : μ ∈ S
    · exact .of_forall fun _ p => (p h).elim
    have d := lt_of_le_of_ne (f.bound _ m) (mt (f.on_face μ m).mpr h)
    have c : Continuous (fun u : ℝ => r + u*s - (μ D + u*μ Z)) := by fun_prop
    have z := (c.tendsto 0).eventually (lt_mem_nhds (by simpa using sub_pos.mpr d :
      0 < r + (0:ℝ)*s - (μ D + 0*μ Z)))
    filter_upwards [z] with u hu
    exact fun _ => sub_pos.mp hu
  obtain ⟨u,h,hu⟩ := ((g.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    self_mem_nhdsWithin).exists
  have p : 0 < u := hu
  refine ⟨u,p,fun _ a => f.subset a.1,?_,?_⟩
  · intro μ m
    rw [map_add,map_smul,smul_eq_mul]
    by_cases a : μ ∈ S
    · exact add_le_add (f.bound _ m) (mul_le_mul_of_nonneg_left (b μ a) p.le)
    exact (h μ m a).le
  · intro μ m
    rw [map_add,map_smul,smul_eq_mul]
    constructor
    · rintro ⟨a,c⟩
      rw [(f.on_face μ m).mp a,c]
    · intro e
      have a : μ ∈ S := by_contra fun q => (h μ m q).ne e
      rw [(f.on_face μ m).mp a] at e
      exact ⟨a,mul_left_cancel₀ p.ne' (add_left_cancel e)⟩

end QINilpotent.PaperII.Face
