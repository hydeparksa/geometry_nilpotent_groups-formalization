module

public import QINilpotent.PaperII.HighestGraph.Action

/-! Link the real Lie-word construction to the Carnot strata. Differentiating the bracket supplies honest Lie derivations. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {l m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}
    {J : Type*} [LieRing J] [LieAlgebra ℝ J] {P : PeriodicModel.Pair ℝ J}
    {b₀ : J}

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem words_stratum (H : Stratified e D i c) (n : ℕ) :
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    RealLayers.words i.range n = stratum e i n := by
    intro chart algebra
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [RealLayers.words,stratum,ih]
      congr 1
      ext z
      constructor
      · rintro ⟨_,⟨x,rfl⟩,y,m,rfl⟩
        exact ⟨x,y,m,rfl⟩
      rintro ⟨x,y,m,rfl⟩
      exact ⟨_,⟨x,rfl⟩,y,m,rfl⟩

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem generated (H : Stratified e D i c) :
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    LieSubalgebra.lieSpan ℝ L (Set.range i) = ⊤ := by
    intro chart algebra
    let R := LieSubalgebra.lieSpan ℝ L (Set.range i)
    have gen (x) : i x ∈ R := LieSubalgebra.subset_lieSpan ⟨x,rfl⟩
    have full : (⊤ : Submodule ℝ L) ≤ R.toSubmodule := by
      rw [← H.total]
      exact iSup_le (stratum_le gen (fun x _ m => R.lie_mem (gen x) m))
    exact top_unique fun _ _ => full trivial

theorem derivation (m : Model H W) (p : X ∈ alg (fullGroup H.horizontal)) :
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    ∃ B : LieDerivation ℝ L L, (∀ x, B (i x) = i (X x)) ∧ B.toLinearMap = m.infinitesimal X := by
    intro chart algebra
    have l (u v : L) : m.infinitesimal X ⁅u,v⁆ =
        ⁅m.infinitesimal X u,v⁆ + ⁅u,m.infinitesimal X v⁆ := by
      have w := (e.ad.hasFDerivAt.comp_hasDerivAt 0 (m.derivative p u)).clm_apply
        (m.derivative p v)
      have a (s) : extend H (flow X s) (e.ad u v) =
          e.ad (extend H (flow X s) u) (extend H (flow X s) v) := by
        obtain ⟨A,b,g⟩ := (closed_full H).line p s
        rw [← g]
        exact Homology.bracket (extend_realises H b) _ _
      have t := (m.derivative p _).unique (w.congr_of_eventuallyEq (.of_forall a))
      simp only [Function.comp_apply,flow_unit,extend_one,one_apply_eq_self] at t
      exact t
    refine ⟨⟨m.infinitesimal X,?_⟩,m.first p,rfl⟩
    intro u v
    rw [l,← lie_skew (m.infinitesimal X u) v,sub_eq_add_neg,add_comm]

end QINilpotent.PaperII.RankOne
