module

public import QINilpotent.PaperII.Pairs.Cover

/-! A moved endpoint exhibits a selected vertical vector
landing on the other side. Thus the volume tests recognise the
assignment of the selected horizontal space. -/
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

theorem Choice.splitting (p : Choice e i σ Y S U) (l : CompactCase.Lines H T)
    (t : Acts H Y A) (d : Cut.Selection H A (faceSpace S) M U) :
    FlagVolume.Splitting H (faceSpace S) (Cut.left H A (faceSpace S) M) (Cut.right A U) := by
  obtain ⟨a,m⟩ := t.realised
  refine d.splitting m (p.horizontal l t M) (p.second l t d) ?_
  intro b B mb ne
  obtain ⟨α,hα,v,hv,out⟩ := moved ne
  obtain ⟨β,hβ,⟨x,hx,y,hy,n⟩,_⟩ := p.paired _ hα
  have hn : b x ∉ faceSpace S := by
    intro k
    rw [axis l hx (left_ne n)] at hv
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact out (by rw [map_smul]; exact Submodule.smul_mem _ r k)
  obtain ⟨γ,hg⟩ := image_weight l (mb.mem H) hx (left_ne n)
  obtain ⟨δ,hd⟩ := image_weight l (mb.mem H) hy (right_ne n)
  refine ⟨_,chosen_left d (in_face hα hx) (in_face hβ hy) m,n,?_⟩
  rw [Homology.bracket mb,show B (i x) = i (b x) from (lifts mb).first x,
    show B (i y) = i (b y) from (lifts mb).first y]
  exact ⟨p.rejected t hg hd (fun h => hn (in_face h hg)),H.first_ad _ _⟩

open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {μ : MeasureTheory.Measure G}
    [MeasureTheory.Measure.IsHaarMeasure μ] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] {B : G ≃ G}

theorem Choice.top (p : Choice e i σ Y S U) (l : CompactCase.Lines H T) (ne : S.Nonempty)
    (t : Acts H Y A) (d : Cut.Selection H A (faceSpace S) M U)
    (norm : Normalised H.horizontal μ B) (irr : irreducibleBlocks H.horizontal μ B) :
    faceSpace S = ⊤ :=
  force l p.sub ne (p.splitting l t d) norm irr

end QINilpotent.PaperII.Pairs
