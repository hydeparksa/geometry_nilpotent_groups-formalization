module

public import QINilpotent.PaperII.Span.Centre
public import QINilpotent.PaperII.Pairs.Conclusion
public import QINilpotent.PaperII.Face.Conclusion

/-! The weight-indexed summands form a direct decomposition
permuted by the full group. If there are several, every subspace
of the original summand satisfies the noncommutation test. -/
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
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}

noncomputable def summands (M : Subgroup (V ≃ₗ[ℝ] V)) (S : Set (T →ₗ[ℝ] ℝ)) (a : S) :=
  cyclic M (hSpace T a.val)

omit [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] in
theorem Family.decomp (f : Family (fullGroup H.horizontal) Y μ S) :
    Relation.Decomposition H.horizontal (summands (fullGroup H.horizontal) S) where
  ind := by
    apply OrthogonalFamily.independent
    exact fun a b n x y => (f.orthogonal b.property a.property
      (fun e => n (Subtype.ext e.symm)) y.property) _ x.property
  total := f.spans (fun ν m => le_iSup (summands _ S) ⟨ν,m⟩)
  perm := by
    intro a g m
    obtain ⟨W,w,k⟩ := summand_permuted f.torus f.closed f.polar f.regular
      (f.index a.property) (mem_operators.mpr m)
    obtain ⟨ν,b,rfl⟩ := f.recognise w
    exact ⟨⟨ν,b⟩,k⟩

theorem Family.internal (f : Family (fullGroup H.horizontal) Y μ S)
    (n : Normalised H.horizontal vol B) (irr : irreducibleBlocks H.horizontal vol B)
    (pr : cyclic (fullGroup H.horizontal) (hSpace T μ) ≠ ⊤)
    (sub : E ≤ cyclic (fullGroup H.horizontal) (hSpace T μ)) :
    Euler.Noncommuting e (i.comp E.subtype) := by
  have : Finite S := f.finite.to_subtype
  have nz : cyclic (fullGroup H.horizontal) (hSpace T μ) ≠ ⊥ :=
    fun h => f.top.occurs (bot_unique ((le_cyclic (fullGroup H.horizontal) (hSpace T μ)).trans h.le))
  exact Relation.noncommuting (ι := S) (R := summands (fullGroup H.horizontal) S) (j := ⟨μ,f.first⟩) f.decomp n irr nz pr sub

theorem Family.excludes (f : Family (fullGroup H.horizontal) Y μ S)
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0) (n : Normalised H.horizontal vol B)
    (irr : irreducibleBlocks H.horizontal vol B) (g : Exposes Z r R)
    (a : α ∈ R) (b : β ∈ hWeights T) (off : β ∉ R) (d : 2 ≤ finrank ℝ (faceSpace R)) :
    ¬ Euler.Noncommuting e (i.comp (faceSpace R).subtype) := by
  obtain ⟨U,u,p⟩ := positive_face f.toChamber (f.scalar n irr) g a b off
  intro t
  exact CompactCase.failure n (Face.exposed_affinity vol f.polar f.irr nz f.torus g d t u p)

theorem Family.omits (f : Family M Y μ S) : ∃ γ ∈ hWeights T, γ ∉ S := by
  obtain ⟨α,a⟩ := f.active_nonempty (f.top.highest M) f.irr f.noncompact
  obtain ⟨X,h,n⟩ := mem_adjointWeights.mp a.1.2
  obtain ⟨x,m,w⟩ := mem_weights.mp f.top.occurs
  refine ⟨μ + -α,mem_weights.mpr ⟨_,root_shift h m,f.move (f.top.highest M) a h n m w⟩,?_⟩
  intro u
  have e := f.axis_value u f.first
  have p := (f.axis_pos a.1).mpr ⟨μ,f.first,a⟩
  rw [LinearMap.add_apply,LinearMap.neg_apply] at e
  linarith

theorem Family.line (f : Family (fullGroup H.horizontal) Y μ S)
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0) (n : Normalised H.horizontal vol B)
    (irr : irreducibleBlocks H.horizontal vol B)
    (pr : cyclic (fullGroup H.horizontal) (hSpace T μ) ≠ ⊤) :
    finrank ℝ (hSpace T μ) = 1 := by
  refine le_antisymm ?_ (Submodule.one_le_finrank_iff.mpr f.top.occurs)
  by_contra! h
  obtain ⟨γ,m,w⟩ := f.omits
  have off : γ ∉ ({μ} : Set _) := fun e => w (mem_singleton_iff.mp e ▸ f.first)
  have ex := f.excludes nz n irr (expose_singleton f.top f.sep) (mem_singleton μ) m off
  rw [face_singleton] at ex
  exact ex h (f.internal n irr pr (le_cyclic _ _))

theorem Family.different (f : Family (fullGroup H.horizontal) Y μ S)
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0) (n : Normalised H.horizontal vol B)
    (irr : irreducibleBlocks H.horizontal vol B)
    (pr : cyclic (fullGroup H.horizontal) (hSpace T μ) ≠ ⊤) :
    ¬ ∀ ν ∈ S, active (fullGroup H.horizontal) Y ν = active (fullGroup H.horizontal) Y μ := by
  intro same
  obtain ⟨Z,R,g,b,d⟩ := f.single same
  obtain ⟨ν,m,k⟩ := f.others pr
  have a := (g.on_face μ f.top.occurs).mpr rfl
  have off : ν ∉ R := by
    intro w
    obtain ⟨x,hx,t⟩ := mem_weights.mp (f.occurs m)
    have h := f.orthogonal m f.first k (le_cyclic _ _ hx)
    exact t (inner_self_eq_zero.mp (h x (b (in_face w hx))))
  exact f.excludes nz n irr g a (f.occurs m) off d (f.internal n irr pr b)

end QINilpotent.PaperII.Span
