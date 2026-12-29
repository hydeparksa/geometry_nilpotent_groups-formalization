module

public import QINilpotent.PaperII.FlagVolume.Union

/-! Apply the target divergence identity to a finite family of
cycles. Recognition only needs finiteness of the horizontal orbit. -/
@[expose] public section
namespace QINilpotent.PaperII.FlagVolume
open Module Filter Topology Set Metric Variation Adapted Forms Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {K P Q : Submodule ℝ L} {x y z : L} {α : Form L n} {q : ℕ}
    {v : V} {u : Basis (Fin (n+1)) ℝ P} {d : Fin (n+1) → ℕ}
    [FiniteDimensional ℝ V] {E F : Submodule ℝ V}
    {a' : V ≃ₗ[ℝ] V} {U : L →L[ℝ] L} {C : Chain L (n+1)}
open MeasureTheory Measure NNReal Assignment Weak
variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {S : G → Prop} {B : G ≃ G} {k l : ℝ≥0} {s : Set (Submodule ℝ V)}

theorem Splitting.invariant (h : Splitting H E P Q) (F : Submodule ℝ V)
    (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm) :
    invariantAlong H.horizontal μ E (assigned H.horizontal B E F) := by
  intro v hv
  by_cases ne : v = 0
  · subst v
    simp [Horizontal.lift,e.zero]
  obtain ⟨n,q,α,t,ha,wa,hc,ts⟩ := h.finite F hv ne
  obtain ⟨w,hw,closed⟩ := red_closed H μ hf hi
  let W (j : t) := targetField H B w j.val α
  apply union_flow H ne W
  · exact fun j => closed _ _ (hc _ j.property).1 ha (hc _ j.property).2 wa
  filter_upwards [(inverse_quasi D μ hf hi).ae (H.ae_block μ hf)] with y hy
  obtain ⟨f,hf'⟩ := hy
  let a := LinearEquiv.ofBijective f (H.block_equiv hf hi hf').1
  have m : Realises H a (pansu e D B (B.symm y)) := block_realises H hf hi hf'
  obtain ⟨p,iff⟩ := ts m
  have he : assigned H.horizontal B E F y ↔ F.map a.toLinearMap = E := by
    refine ⟨?_,fun eq => ⟨a,hf',eq⟩⟩
    rintro ⟨d,hd,hd'⟩
    change F.map f = E
    rwa [hf'.unique hd]
  rw [he,iff]
  have nz (j : t) : W j y ≠ 0 ↔
      b H (pushChain (pansu e D B (B.symm y)) _ j.val) α ≠ 0 :=
    smul_ne_zero_iff.trans (and_iff_right (hw.pos y).ne')
  refine ⟨?_,?_,?_⟩
  · intro j
    obtain ⟨r,eq⟩ := p _ j.property
    refine ⟨w y * r,?_⟩
    change w y • b H (pushChain _ _ j.val) α = _
    rw [eq,smul_smul]
  · rintro ⟨z,hz,hz'⟩
    exact ⟨⟨z,hz⟩,(nz ⟨z,hz⟩).mpr hz'⟩
  · rintro ⟨j,hj⟩
    exact ⟨_,j.property,(nz j).mp hj⟩

theorem Splitting.trivial (h : Splitting H E P Q) (ne : E ≠ ⊥) (fin : s.Finite)
    (perm : ∀ a ∈ fullGroup H.horizontal, E.map a.toLinearMap ∈ s)
    (norm : Normalised H.horizontal μ B) (irr : irreducibleBlocks H.horizontal μ B) :
    E = ⊤ := by
  obtain ⟨_,hf,hi⟩ := norm.bilip
  have cover : ∀ a ∈ fullGroup H.horizontal, ∃ F ∈ s, F.map a.toLinearMap = E :=
    fun a ha => ⟨E.map a.symm.toLinearMap,perm _ ((fullGroup H.horizontal).inv_mem ha),
      map_back (a := a.symm) rfl⟩
  obtain ⟨_,_,cst⟩ := recognise H (μ := μ) hf hi fin cover (fun F _ => h.invariant F hf hi)
  exact (cst.trivial H norm irr).resolve_left ne

end QINilpotent.PaperII.FlagVolume
