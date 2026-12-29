module

public import QINilpotent.PaperII.ShortFixed.Theorem
public import QINilpotent.PaperII.SymbolLossStatement.Basic

/-! Reading the first descendant spaces directly from the word filtration. This argument uses neither splitness nor any root multiplicity restriction. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering RankOne
open WallVolume WallSpectrum

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n}
    {f : Alt U (Chain L n) k} {g : Alt U (Chain L (n+1)) k}



theorem first_descendants (s : Summit M Y μ x) (a : α ∈ nodes M Y) {P : Submodule ℝ V} (b : ∀ γ ∈ nodes M Y, ∀ X ∈ rootSpace M T (-γ), X x ∈ P) :
    hSpace T (μ - α) ≤ P := by
  obtain ⟨H,d⟩ := outside s.toChamber (Set.empty_subset _)
  have one (γ) (g : γ ∈ nodes M Y) : γ H = 1 := d.unit γ g (by simp)
  have t {ν : T →ₗ[ℝ] ℝ} {y : V} (h : Word M μ (nodes M Y) ν y) (l : ν H = μ H - 1) :
      y ∈ P := by
    cases h with
    | start => linarith
    | @lower ν v γ X w g m =>
      rw [LinearMap.sub_apply,one γ g] at l
      have u := w.restrict d (sub_left_inj.mp l)
      have r : v ∈ hSpace T μ := by
        cases u with
        | start p => exact p
        | lower _ f => exact False.elim f
      obtain ⟨t,rfl⟩ := s.scalar r
      rw [map_smul]
      apply P.smul_mem
      exact b γ g X m
  exact (s.at_weight _).trans (Submodule.span_le.mpr
    (fun _ m => t m (by rw [LinearMap.sub_apply,one α a])))


theorem quadratic_of_first (p : Summit (fullGroup H.horizontal) Y μ x)
    (z : ∀ γ ∈ nodes (fullGroup H.horizontal) Y,
      ∀ X ∈ rootSpace (fullGroup H.horizontal) T (-γ), e.ad (i x) (i (X x)) = 0) :
    SymbolLoss.Quadratic H Y μ := by
  intro α h v hv w hw
  obtain ⟨t,rfl⟩ := p.scalar hv
  have k := first_descendants p h (P := LinearMap.ker ((e.ad (i x)).toLinearMap.comp i)) z hw
  change e.ad (i x) (i w) = 0 at k
  rw [map_smul,map_smul,smul_apply,k,smul_zero]

theorem cubic_of_first (p : Summit (fullGroup H.horizontal) Y μ x)
    (z : ∀ γ ∈ nodes (fullGroup H.horizontal) Y,
      ∀ X ∈ rootSpace (fullGroup H.horizontal) T (-γ), e.ad (i x) (e.ad (i x) (i (X x))) = 0) :
    SymbolLoss.Cubic H Y μ := by
  intro α h v hv w hw
  obtain ⟨t,rfl⟩ := p.scalar hv
  have k := first_descendants p h (P := LinearMap.ker
    ((e.ad (i x)).toLinearMap.comp ((e.ad (i x)).toLinearMap.comp i))) z hw
  change e.ad (i x) (e.ad (i x) (i w)) = 0 at k
  rw [map_smul,map_smul,smul_apply,smul_apply,map_smul,k,smul_zero,smul_zero]

end QINilpotent.PaperII.Short
