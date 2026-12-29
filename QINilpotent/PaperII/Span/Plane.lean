module

public import QINilpotent.PaperII.Span.Summands

/-! A commuting independent pair in a plane forces its
entire bracket to vanish. Apply this to a face consisting of two
generating lines. -/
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

omit [FiniteDimensional ℝ V] in
theorem line_pair (hx : x ∈ hSpace T μ) (nx : x ≠ 0) (hy : y ∈ hSpace T ν) (ny : y ≠ 0)
    (n : μ ≠ ν) : LinearIndependent ℝ ![x,y] := by
  refine linearIndependent_fin2.mpr ⟨ny,fun r h => ?_⟩
  have t := (hSpace T ν).smul_mem r hy
  rw [show r • y = x from h] at t
  exact n (weight_unique hx t nx)

theorem face_plane (hx : x ∈ hSpace T μ) (nx : x ≠ 0) (hy : y ∈ hSpace T ν) (ny : y ≠ 0)
    (n : μ ≠ ν) (m : finrank ℝ (hSpace T μ) = 1) (k : finrank ℝ (hSpace T ν) = 1) :
    finrank ℝ (faceSpace {μ,ν}) = 2 := by
  have eq : faceSpace {μ,ν} = Submodule.span ℝ (range ![x,y]) := by
    refine le_antisymm (face_le ?_) (Submodule.span_le.mpr ?_)
    · rintro γ (rfl|rfl)
      · rw [line_eq hx nx m]
        exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨0,rfl⟩)
      rw [line_eq hy ny k]
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨1,rfl⟩)
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact in_face (mem_insert _ _) hx
    exact in_face (mem_insert_of_mem _ (mem_singleton _)) hy
  rw [eq,finrank_span_eq_card (line_pair hx nx hy ny n),Fintype.card_fin]

omit [FiniteDimensional ℝ L] in
theorem plane_commutes (H : Stratified e D i c) (d : finrank ℝ E = 2)
    (h : ¬ Euler.Noncommuting e (i.comp E.subtype)) (hx : x ∈ E) (hy : y ∈ E) :
    e.ad (i x) (i y) = 0 := by
  unfold Euler.Noncommuting at h
  push Not at h
  obtain ⟨u,v,ind,z⟩ := h
  have p := ind.map' E.subtype (LinearMap.ker_eq_bot.mpr E.injective_subtype)
  rw [show E.subtype ∘ ![u,v] = ![u.val,v.val] by funext j; fin_cases j <;> rfl] at p
  have s : Submodule.span ℝ {u.val,v.val} = E := by
    have a : u.val ∈ Submodule.span ℝ {u.val,v.val} := Submodule.subset_span (mem_insert _ _)
    have b : v.val ∈ Submodule.span ℝ {u.val,v.val} :=
      Submodule.subset_span (mem_insert_of_mem _ (mem_singleton _))
    exact Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (insert_subset u.property (singleton_subset_iff.mpr v.property)))
      (d.le.trans (two_le a b p))
  rw [← s] at hx hy
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hx
  obtain ⟨c,d,rfl⟩ := Submodule.mem_span_pair.mp hy
  change e.ad (i u.val) (i v.val) = 0 at z
  have w : e.ad (i v.val) (i u.val) = 0 := by rw [ExpChart.ad_skew H.smooth,z,neg_zero]
  simp [z,w,ExpChart.ad_self H.smooth]

variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}

theorem Family.commute (f : Family (fullGroup H.horizontal) Y μ S)
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0) (n : Normalised H.horizontal vol B)
    (irr : irreducibleBlocks H.horizontal vol B)
    (pr : cyclic (fullGroup H.horizontal) (hSpace T μ) ≠ ⊤)
    (m : ν ∈ S) (k : ν ≠ μ) (g : Exposes Z r {μ,ν}) (hx : x ∈ hSpace T μ) (nx : x ≠ 0)
    (hy : y ∈ hSpace T ν) (ny : y ≠ 0) : e.ad (i x) (i y) = 0 := by
  obtain ⟨γ,b,w⟩ := f.omits
  have off : γ ∉ ({μ,ν} : Set _) := fun e => w (insert_subset f.first (singleton_subset_iff.mpr m) e)
  have l := f.line nz n irr pr
  have d := face_plane hx nx hy ny k.symm l ((f.dimension m).trans l)
  exact plane_commutes H d (f.excludes nz n irr g (mem_insert _ _) b off d.ge)
    (in_face (mem_insert _ _) hx) (in_face (mem_insert_of_mem _ (mem_singleton _)) hy)

end QINilpotent.PaperII.Span
