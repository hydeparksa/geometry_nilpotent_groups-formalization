module

public import QINilpotent.PaperII.Pairs.AllEnds

/-! The first application of recognition leaves only a matching
on the horizontal lines. Every non-zero bracket has the same
central weight. -/
@[expose] public section
namespace QINilpotent.PaperII.Pairs
open Module Filter Topology Set Metric Variation Adapted Homology Retract MatrixGroup Roots Orbit Centre CompactCase
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {T : Submodule ℝ (V →L[ℝ] V)} {α β : T →ₗ[ℝ] ℝ}
    {γ δ σ τ : T →ₗ[ℝ] ℝ} {Y Z : T} {x y u v w : V} {z : L}
    {S R : Set (T →ₗ[ℝ] ℝ)} {E : Submodule ℝ V} {M U : Submodule ℝ L}

theorem all_selection (l : CompactCase.Lines H T) (k : Separating e i σ Y)
    (f : ∀ γ ∈ ends e i σ, γ Y = 0) (t : Acts H Y A) :
    Cut.Selection H A (faceSpace (ends e i σ)) (stratum e i 1)
      ((faceSpace (unused e i σ Y)).map i) := by
  let R := unused e i σ Y
  have g : ∀ γ ∈ R, γ Y = 0 := fun _ h => h.1
  refine ⟨fun _ h => t.fix f h,fun v _ w _ => mem_next_stratum v (mem_first_stratum _ _ w),
    ?_,?_,?_,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact Cut.fixed.mpr (t.fix g hv)
  · apply Cut.graded_sub H (n := 0)
    rintro _ ⟨v,_,rfl⟩
    exact mem_first_stratum _ _ _
  · rintro _ ⟨v,hv,rfl⟩ m _
    rw [H.first_incl] at m
    have orth : faceSpace R ≤ (faceSpace (ends e i σ))ᗮ :=
      face_le fun _ h => off_face l.centre.commuting h.2
    exact (congrArg i (inner_self_eq_zero.mp (orth hv v m))).trans (map_zero i)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact unused_commutes k g hx hy
  · rintro x hx _ ⟨y,hy,rfl⟩
    rw [ExpChart.ad_skew H.smooth,unused_commutes k f hy hx,neg_zero]

theorem contains_weight (l : CompactCase.Lines H T) (top : faceSpace S = ⊤)
    (h : α ∈ hWeights T) : α ∈ S := by
  obtain ⟨x,hx,n⟩ := mem_weights.mp h
  by_contra t
  exact n (inner_self_eq_zero.mp (off_face l.centre.commuting t hx x (top.symm ▸ Submodule.mem_top)))

def Matching (e : ExpChart G L) (i : V →ₗ[ℝ] L) (σ : T →ₗ[ℝ] ℝ) :=
  ∀ ⦃α β : T →ₗ[ℝ] ℝ⦄, Edge e i α β → α + β = σ

open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {μ : MeasureTheory.Measure G}
    [MeasureTheory.Measure.IsHaarMeasure μ] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] {B : G ≃ G}

theorem matching (l : CompactCase.Lines H T) (p : Peak e i σ)
    (norm : Normalised H.horizontal μ B) (irr : irreducibleBlocks H.horizontal μ B) :
    Matching e i σ := by
  obtain ⟨Y,k,f⟩ := p.separate l
  obtain ⟨A,t⟩ := acts l Y
  obtain ⟨α,β,h,eq⟩ := p.mem
  have top := (all_choice H k f).top l ⟨_,_,h,eq⟩ t (all_selection l k f t) norm irr
  intro γ δ m
  exact k.identify m (f _ (contains_weight l top m.left)) (f _ (contains_weight l top m.right))

end QINilpotent.PaperII.Pairs
