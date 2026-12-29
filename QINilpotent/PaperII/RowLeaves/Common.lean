module

public import QINilpotent.PaperII.RowLeaves.Coset
public import QINilpotent.PaperII.Differentiation.TangentProjection

/-! A common image plane on good leaves controls every first block.
In the normalisation of red:minimal this already gives invariance
of the original plane. -/
@[expose] public section
namespace QINilpotent.PaperII.RowLeaves
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion Retract Adapted Roots

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G} {k l : ℝ≥0} {g h : G} {z : H.horizontal.H E}
    {a : V →ₗ[ℝ] V} {f : G → G}

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem blocks (hf : LipschitzWith k B)
    (u : Dense {g | Coset H E B g F}) (b : blockAt H.horizontal B h a) : E.map a ≤ F := by
  have t (z : H.horizontal.H E) :
      H.horizontal.p (B (h * z.val)) - H.horizontal.p (B h) ∈ F := by
    have q : Continuous (fun x => H.horizontal.p (B (x * z.val)) - H.horizontal.p (B x)) :=
      (H.horizontal.cont.comp (hf.continuous.comp (continuous_id.mul continuous_const))).sub
        (H.horizontal.cont.comp hf.continuous)
    exact closure_minimal (fun x hx => Coset.direction hx z)
      (F.isClosed_of_finiteDimensional.preimage q) (u h)
  rintro _ ⟨v,m,rfl⟩
  obtain ⟨A,lim,_,lift⟩ := b
  have w := (H.horizontal.cont.tendsto _).comp (lim (H.horizontal.lift v))
  rw [lift,show H.horizontal.p (H.horizontal.lift (a v)) = a v from H.horizontal.proj _] at w
  apply F.isClosed_of_finiteDimensional.mem_of_tendsto w
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Function.comp_apply,projected_rescale _ _ _ hr]
  exact F.smul_mem _ (t ⟨_,H.horizontal.scale_H E r hr _ (H.horizontal.mem_H E m)⟩)

theorem common (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm)
    (u : ∀ᵐ g ∂vol, Good H E B g) :
    ∃ F : Submodule ℝ V, finrank ℝ F ≤ finrank ℝ E ∧ Dense {g | Coset H E B g F} := by
  obtain ⟨g,⟨F,p⟩,s⟩ := (u.and (slice H E (H.ae_block vol hf))).exists
  obtain ⟨z,eq,⟨a,b⟩⟩ := (p.fixed.and s).exists
  have t : Coset H E B g F := by
    simpa only [Coset,translated,Subgroup.coe_one,mul_one] using p.coset
  refine ⟨F,?_,dense_of_ae (μ := vol) ?_⟩
  · rw [← eq,image_plane hf b]
    exact Submodule.finrank_map_le _ _
  filter_upwards [u] with h q
  obtain ⟨W,j⟩ := coset_of_good q
  have m := le_antisymm (Coset.le hf hi j t) (Coset.le hf hi t j)
  rwa [← m]

theorem trivial (n : Normalised H.horizontal vol B) (irr : irreducibleBlocks H.horizontal vol B)
    (u : ∀ᵐ g ∂vol, Good H E B g) : E = ⊥ ∨ E = ⊤ := by
  obtain ⟨_,hf,hi⟩ := n.bilip
  obtain ⟨F,w,m⟩ := common hf hi u
  have t : E ≤ F := by simpa using blocks hf m n.attained
  have p := Submodule.eq_of_le_of_finrank_le t w
  subst F
  apply irr E
  filter_upwards with x a b
  let j := LinearEquiv.ofBijective a (H.block_equiv hf hi b).1
  exact Submodule.eq_of_le_of_finrank_le (blocks hf m b)
    (j.finrank_map_eq E).ge

end QINilpotent.PaperII.RowLeaves
