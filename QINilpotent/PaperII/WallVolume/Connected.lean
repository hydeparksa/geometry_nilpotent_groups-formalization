module

public import QINilpotent.PaperII.WallVolume.Orientation

/-! The positive volume is fixed by the connected neutral group. -/
@[expose] public section
namespace QINilpotent.PaperII.WallVolume
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U R₀ : V →L[ℝ] V}

theorem connected_real (c : ClosedGroup M) (f : connected M T → ℝ)
    (cont : Continuous f) (one : f ⟨1,principal_one _⟩ = 1)
    (mul : ∀ a b : connected M T,
      f ⟨a.val * b.val,principal_mul a.property b.property⟩ = f a * f b)
    (a : connected M T) : f a = 1 := by
  let i : connected M T := ⟨1,principal_one _⟩
  let inv (x : connected M T) : connected M T := ⟨(x.val)†,connected_adj x.property⟩
  have unit (x : connected M T) : f (inv x) * f x = 1 := by
    rw [← mul]
    exact (congrArg f (Subtype.ext (mem_K.mp (connected_mem x.property).1).2)).trans one
  have : PreconnectedSpace (connected M T) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  have p : 0 < f a := by
    by_contra! h
    obtain ⟨b,_,e⟩ := isPreconnected_univ.intermediate_value
      (Set.mem_univ a) (Set.mem_univ i) cont.continuousOn
      (show (0:ℝ) ∈ Set.Icc (f a) (f i) from ⟨h,zero_le_one.trans_eq one.symm⟩)
    have t := unit b
    rw [e,mul_zero] at t
    exact zero_ne_one t
  have : CompactSpace (connected M T) := isCompact_iff_compactSpace.mp (connected_compact c T)
  obtain ⟨b,_,m⟩ := isCompact_univ.exists_isMaxOn ⟨i,Set.mem_univ _⟩ cont.continuousOn
  have bp : 0 < f b := zero_lt_one.trans_le (one.symm.trans_le (m (Set.mem_univ _)))
  have le (x : connected M T) : f x ≤ 1 :=
    le_of_mul_le_mul_right ((mul x b).symm.trans_le ((m (Set.mem_univ _)).trans_eq
      (one_mul _).symm)) bp
  exact le_antisymm (le a) ((unit a).symm.trans_le (mul_le_of_le_one_left p.le (le _)))

theorem orient_connected (d : Setting H Y μ α θ) (m : Member (fullGroup H.horizontal) Y α X)
    (h : X ∈ connected (fullGroup H.horizontal) T) : m.orient d = 1 := by
  let a (x : connected (fullGroup H.horizontal) T) : Member (fullGroup H.horizontal) Y α x.val :=
    Member.connected d.closed x.property
  refine connected_real d.closed (fun x => (a x).orient d) ?_
    (Member.orient_one _ d) (fun x y => (a x).orient_mul (a y) d) ⟨X,h⟩
  refine cont_det (fun x => (a x).onPositive d) ?_
  intro u
  apply continuous_induced_rng.mpr
  exact (ContinuousLinearMap.apply ℝ L u.val).continuous.comp
    ((extend_cont H).comp continuous_subtypeVal)

end QINilpotent.PaperII.WallVolume
