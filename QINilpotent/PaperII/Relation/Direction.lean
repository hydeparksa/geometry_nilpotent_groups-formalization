module

public import QINilpotent.PaperII.Relation.Line

/-! A line whose projected derivative belongs to a fixed
subspace almost everywhere has all projected increments in that
subspace. The condition on increments is closed in the base point. -/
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

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem line_in (H : Stratified e D i c) (hf : LipschitzWith k B)
    (h : ∀ᵐ t : ℝ, ∃ A, blockAt H.horizontal B (path H.horizontal x v t) A ∧ A v ∈ F)
    (t : ℝ) :
    H.horizontal.p (B (path H.horizontal x v t)) - H.horizontal.p (B x) ∈ F := by
  obtain ⟨_,u⟩ := path_lip H.horizontal x v
  obtain ⟨_,p⟩ := H.horizontal.proj_lip
  let f := H.horizontal.p ∘ B ∘ path H.horizontal x v
  have lip := p.comp (hf.comp u)
  obtain ⟨R,d⟩ := F.exists_isCompl
  let T := (R.projectionOnto F d.symm).toContinuousLinearMap
  have eq : T (f t) = T (f 0) := by
    apply form_sep
    intro ξ
    let ψ := ξ.comp T
    refine scalar_constant (ψ.lipschitzWith.comp lip) ?_ 0 t
    filter_upwards [h] with r hr
    obtain ⟨A,m,g⟩ := hr
    have q := ψ.hasFDerivAt.comp_hasDerivAt r (line_derivative H hf m)
    have z : ψ (A v) = 0 := by
      rw [ContinuousLinearMap.comp_apply,show T (A v) = 0 from
        (Submodule.projectionOnto_apply_eq_zero_iff d.symm).mpr g,map_zero]
    rw [z] at q
    exact q
  have mem : f t - f 0 ∈ F := (Submodule.projectionOnto_apply_eq_zero_iff d.symm).mp
    (show T (f t - f 0) = 0 by rw [map_sub,eq,sub_self])
  simpa only [f,Function.comp_apply,path,Horizontal.lift,zero_smul,map_zero,e.zero,mul_one] using mem

def Invariant (P : Horizontal e D V) (μ : Measure G) (v : V) (S : G → Prop) :=
  ∀ᵐ x ∂μ, ∀ᵐ t : ℝ, S x → S (path P x v t)

def imageEvent (P : Horizontal e D V) (B : G ≃ G) (E F : Submodule ℝ V) (x : G) :=
  ∃ A : V →ₗ[ℝ] V, blockAt P B x A ∧ E.map A = F

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] in
theorem increments (H : Stratified e D i c) (hf : LipschitzWith k B) (hv : v ∈ E)
    (inv : Invariant H.horizontal μ v (imageEvent H.horizontal B E F))
    (hx : x ∈ essential μ (imageEvent H.horizontal B E F)) (t : ℝ) :
    H.horizontal.p (B (path H.horizontal x v t)) - H.horizontal.p (B x) ∈ F := by
  have c : Continuous (fun z => H.horizontal.p (B z)) := H.horizontal.cont.comp hf.continuous
  have closed : IsClosed {z | H.horizontal.p (B (path H.horizontal z v t)) - H.horizontal.p (B z) ∈ F} :=
    F.isClosed_of_finiteDimensional.preimage ((c.comp (continuous_id.mul continuous_const)).sub c)
  refine essential_subset closed ?_ hx
  filter_upwards [inv] with y hy
  intro s
  apply line_in H hf _ t
  filter_upwards [hy] with r hr
  obtain ⟨A,m,g⟩ := hr s
  exact ⟨_,m,g ▸ (show A v ∈ E.map A from ⟨v,hv,rfl⟩)⟩

end QINilpotent.PaperII.Relation
