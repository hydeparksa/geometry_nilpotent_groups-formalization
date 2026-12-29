module

public import QINilpotent.PaperII.Relation.Indicator

/-! The assignment conclusion of Lemma red:relation. -/
@[expose] public section
namespace QINilpotent.PaperII.Relation
open Module Filter Topology Set Metric Weak Forms MeasureTheory NNReal
open MeasureTheory.Measure (IsHaarMeasure)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {ξ η ζ : V →L[ℝ] ℝ} {C : Form V 2 →L[ℝ] ℂ}
    {A : V →ₗ[ℝ] V} {J K : V →L[ℝ] V} {a : G → ℂ}
    {P : L →L[ℝ] L} {b χ : G → ℝ} {x y : G}
    {E F W : Submodule ℝ V} {v w : V} {s : Set (Submodule ℝ V)}
    [LocallyCompactSpace G] [IsIsometricSMul G G] {B : G ≃ G} {k l : ℝ≥0}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] {S : G → Prop}
open Assignment
variable {ι : Type*} [Finite ι] {R : ι → Submodule ℝ V} {j d : ι}

omit [FiniteDimensional ℝ V] in
theorem flag_one (h : flag F v ≠ 0) : flag F v = 1 := by
  simp [flag,(flag_ne v).mp h]

theorem constant (r : Decomposition H.horizontal R) (hf : LipschitzWith k B)
    (hi : LipschitzWith l B.symm) {z : Chain V 2} (h : RelationOn e i z)
    (s : Supported z (R j)) (ne : z ≠ 0) :
    ∃ d, constantAssignment H.horizontal μ B (R j) (R d) := by
  obtain ⟨ξ,nv⟩ := exists_contraction ne
  let v := contract z (cov ξ)
  have hv : v ∈ R j := s ξ
  refine line_recognition H hf hi hv nv r.ind.pairwiseDisjoint (r.perm j) ?_
  intro d
  obtain ⟨J,g,k⟩ := r.projection d
  let u := indicator H B v (R d)
  have step : ∀ᵐ x ∂μ, ∀ A, blockAt H.horizontal B x A →
      ∀ w ∈ R j, J (A w) = u x • A w := by
    filter_upwards with x
    intro A m w hw
    let a := LinearEquiv.ofBijective A (H.block_equiv hf hi m).1
    obtain ⟨q,hq⟩ := r.perm j a (blockAt.mem_fullGroup (a := a) m hf hi)
    change (R j).map A = R q at hq
    have im : A w ∈ R q := hq ▸ (show A w ∈ (R j).map A from ⟨w,hw,rfl⟩)
    by_cases n : q = d
    · subst q
      have t : u x = 1 := flag_one ((indicator_eval r hf hi hv nv m d).mpr hq)
      rw [g _ im,t,one_smul]
    have t : u x = 0 := by
      by_contra ht
      have hd := (indicator_eval r hf hi hv nv m d).mp ht
      have hm : A v ∈ (R j).map A := ⟨v,hv,rfl⟩
      exact (map_ne_zero_iff a a.injective).mpr nv
        (Submodule.disjoint_def.mp (r.ind.pairwiseDisjoint n) (A v)
          (hq ▸ hm) (hd ▸ hm))
    rw [k q n _ im,t,zero_smul]
  have dz := real_derivative H hf hi h s step ⟨1,Eventually.of_forall fun x => flag_bound _ _⟩ ξ
  refine scalar_flow H (S := imageEvent H.horizontal B (R j) (R d))
    (v := v) (indicator_local H hf v (R d)) dz ?_
  filter_upwards [H.ae_block μ hf] with x hx
  obtain ⟨A,m⟩ := hx
  rw [indicator_eval r hf hi hv nv m]
  refine ⟨fun h => ⟨A,m,h⟩,?_⟩
  rintro ⟨U,u,p⟩
  rwa [m.unique u]

end QINilpotent.PaperII.Relation
