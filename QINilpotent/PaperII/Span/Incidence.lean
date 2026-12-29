module

public import QINilpotent.PaperII.Span.Plane

/-! Use every pair admitting commuting witnesses in both directions.
Invariance then follows from the intrinsic definition of the graph. -/
@[expose] public section
namespace QINilpotent.PaperII.Span
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Retract
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
open MeasureTheory Measure
variable {ι : Type*} {P : ι → Submodule ℝ V} {a b : ι} {g : V ≃ₗ[ℝ] V}

def Adj (e : ExpChart G L) (i : V →ₗ[ℝ] L) (P : ι → Submodule ℝ V) (a b : ι) :=
  a ≠ b ∧ Graph.Edge e i (P a) (P b) ∧ Graph.Edge e i (P b) (P a)

theorem edge_map (hg : g ∈ fullGroup H.horizontal) (p : Graph.Edge e i E F) :
    Graph.Edge e i (E.map g.toLinearMap) (F.map g.toLinearMap) := by
  obtain ⟨v,hv,w,hw,ind,u,hu,nu,f,h⟩ := p
  have l := ind.map' g.toLinearMap (LinearMap.ker_eq_bot.mpr g.injective)
  rw [show g.toLinearMap ∘ ![v,w] = ![g v,g w] by funext j; fin_cases j <;> rfl] at l
  exact ⟨g v,⟨v,hv,rfl⟩,g w,⟨w,hw,rfl⟩,l,g u,⟨u,hu,rfl⟩,g.map_ne_zero_iff.mpr nu,
    Graph.commute_image (mem_operators.mpr hg) f,Graph.commute_image (mem_operators.mpr hg) h⟩

theorem edge_iff (hg : g ∈ fullGroup H.horizontal) :
    Graph.Edge e i (E.map g.toLinearMap) (F.map g.toLinearMap) ↔ Graph.Edge e i E F := by
  refine ⟨fun p => ?_,edge_map hg⟩
  have h : g.symm ∈ fullGroup H.horizontal := (fullGroup H.horizontal).inv_mem hg
  have k (W : Submodule ℝ V) : (W.map g.toLinearMap).map g.symm.toLinearMap = W := by
    ext x
    simp [Submodule.map_equiv_eq_comap_symm]
  simpa only [k] using edge_map h p

theorem configuration [Finite ι] (r : Relation.Decomposition H.horizontal P)
    (s : ∀ j, Graph.Simple (fullGroup H.horizontal) (P j)) :
    Graph.Configuration H P (Adj e i P) where
  decomp := r
  simple := s
  loopless := fun _ h => h.1 rfl
  symm := fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩
  acts := by
    intro g hg
    choose τ h using fun j => r.perm j g hg
    have inj : Function.Injective τ := by
      intro a b eq
      apply r.ind.injective (fun j => (s j).ne)
      apply Submodule.map_injective_of_injective (f := g.toLinearMap) g.injective
      rw [h,h,eq]
    refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp inj),h,?_⟩
    intro a b
    change Adj e i P (τ a) (τ b) ↔ _
    unfold Adj
    rw [← h a,← h b,edge_iff hg,edge_iff hg,ne_eq,inj.eq_iff]
  edge := fun _ _ h => h.2.1

end QINilpotent.PaperII.Span
