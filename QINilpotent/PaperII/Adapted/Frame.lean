module

public import QINilpotent.PaperII.Adapted.Relations

/-! Changing the horizontal frame leaves the Carnot group and its
distance unchanged. A Euclidean frame records an inner product by
transport without introducing a second norm on the same Lean type. -/
@[expose] public section
namespace QINilpotent.PaperII.Adapted
open Module Filter Topology Set Metric
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (b : U ≃ₗ[ℝ] V)

theorem frame_stratum (e : ExpChart G L) (i : V →ₗ[ℝ] L) (j : ℕ) :
    stratum e (i.comp b.toLinearMap) j = stratum e i j := by
  induction j with
  | zero => rw [stratum,stratum,LinearMap.range_comp,b.range,Submodule.map_top]
  | succ j ih =>
    rw [stratum,stratum,ih]
    congr 1
    ext x
    constructor
    · rintro ⟨v,y,hy,rfl⟩
      exact ⟨b v,y,hy,rfl⟩
    · rintro ⟨v,y,hy,rfl⟩
      obtain ⟨w,rfl⟩ := b.surjective v
      exact ⟨w,y,hy,rfl⟩

include H in
theorem reframe : Stratified e D (i.comp b.toLinearMap) c where
  smooth := H.smooth
  injective := H.injective.comp b.injective
  scale := by
    intro r hr v
    change D.δ r (e.exp (i (b v))) = e.exp (i (b (r • v)))
    rw [map_smul b,H.scale hr]
  total := by simp only [frame_stratum,H.total]
  stop := by rw [frame_stratum,H.stop]

theorem frame_first (hs : H.tensor.first = ⊥) : (reframe H b).tensor.first = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have u : b x ∈ H.tensor.first := by
    apply H.tensor.mem_first.mpr
    intro v w
    obtain ⟨v,rfl⟩ := b.surjective v
    obtain ⟨w,rfl⟩ := b.surjective w
    exact (reframe H b).tensor.mem_first.mp hx v w
  rw [hs,Submodule.mem_bot] at u
  exact b.injective (u.trans (map_zero b).symm)

variable [FiniteDimensional ℝ L]

theorem frame_group (a : U ≃ₗ[ℝ] U) :
    a ∈ fullGroup (reframe H b).horizontal ↔
      (b.symm.trans a).trans b ∈ fullGroup H.horizontal := by
  constructor
  · rintro ⟨u,hu,f⟩
    refine ⟨u,hu,fun x => ?_⟩
    obtain ⟨v,rfl⟩ := b.surjective x
    simp only [LinearEquiv.trans_apply,b.symm_apply_apply]
    exact f v
  · rintro ⟨u,hu,f⟩
    refine ⟨u,hu,fun x => ?_⟩
    have d := f (b x)
    simp only [LinearEquiv.trans_apply,b.symm_apply_apply] at d
    exact d

theorem frame_irreducible (hi : ∀ E : Submodule ℝ V,
    (∀ a ∈ fullGroup H.horizontal, E.map a.toLinearMap = E) → E = ⊥ ∨ E = ⊤) :
    Irreducible (fullGroup (reframe H b).horizontal) := by
  intro E h
  have eq (a : V ≃ₗ[ℝ] V) (ha : a ∈ fullGroup H.horizontal) :
      (E.map b.toLinearMap).map a.toLinearMap = E.map b.toLinearMap := by
    let m := (b.trans a).trans b.symm
    have hm : m ∈ fullGroup (reframe H b).horizontal := by
      rw [frame_group,show (b.symm.trans m).trans b = a from by ext; simp [m]]
      exact ha
    have k : a.toLinearMap.comp b.toLinearMap = b.toLinearMap.comp m.toLinearMap := by
      ext
      simp [m]
    rw [← Submodule.map_comp,k,Submodule.map_comp,h m hm]
  have inj := Submodule.map_injective_of_injective (f := b.toLinearMap) b.injective
  rcases hi _ eq with z|t
  · exact Or.inl (inj (by rw [z,Submodule.map_bot]))
  · exact Or.inr (inj (by rw [t,Submodule.map_top,b.range]))

theorem choose_frame [FiniteDimensional ℝ U] (b : U ≃ₗ[ℝ] V)
    (hi : ∀ E : Submodule ℝ V,
      (∀ a ∈ fullGroup H.horizontal, E.map a.toLinearMap = E) → E = ⊥ ∨ E = ⊤) :
    ∃ d : U ≃ₗ[ℝ] V, PolarGroup (fullGroup (reframe H d).horizontal) := by
  obtain ⟨g,hg⟩ := adapted (reframe H b) (frame_irreducible H b hi)
  have eq : fullGroup (reframe H (g.symm.trans b)).horizontal =
      conjugate (fullGroup (reframe H b).horizontal) g := by
    ext a
    rw [frame_group H (g.symm.trans b),mem_conjugate,frame_group H b]
    rfl
  exact ⟨g.symm.trans b,eq.symm ▸ hg⟩

theorem mult_metric [FiniteDimensional ℝ V]
    (hi : ∀ E : Submodule ℝ V,
      (∀ a ∈ fullGroup H.horizontal, E.map a.toLinearMap = E) → E = ⊥ ∨ E = ⊤) :
    ∃ b : EuclideanSpace ℝ (Fin (finrank ℝ V)) ≃ₗ[ℝ] V,
      PolarGroup (fullGroup (reframe H b).horizontal) :=
  choose_frame H (LinearEquiv.ofFinrankEq _ _ finrank_euclideanSpace_fin) hi

end QINilpotent.PaperII.Adapted
