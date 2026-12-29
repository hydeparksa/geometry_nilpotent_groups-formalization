module

public import QINilpotent.PaperI.NetRange.Size

/-! A sum of cubic words of one total weight is multiplied by one scalar. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r t : ℝ} {δ : G →* G} (cont : Continuous δ)
    (act : ∀ v, δ (H.horizontal.lift v) = H.horizontal.lift (stretch f r t v))

noncomputable def cubics (s : ℚ) : Submodule ℝ L :=
  Submodule.span ℝ {y | ∃ (l m n : ℚ) (x v w : V), x ∈ f.layer l ∧ v ∈ f.layer m ∧
    w ∈ f.layer n ∧ l+m+n = s ∧ H.tensor.T x v w = y}

theorem side_triple (ht : 0 < t) (l m n : ℚ) :
    side r t l * (side r t m * side r t n) = r^3 * t^(((l+m+n:ℚ):ℝ)-3/2) := by
  simp only [side,Rat.cast_add]
  rw [show (l:ℝ)+m+n-3/2 = ((l:ℝ)-1/2) + ((m:ℝ)-1/2 + ((n:ℝ)-1/2)) by ring,
    Real.rpow_add ht,Real.rpow_add ht]
  ring

include act
omit [FiniteDimensional ℝ V]

theorem stretch_point (w : List V) :
    wordPoint H (w.map (stretch f r t)) = δ (wordPoint H w) := by
  induction w with
  | nil => simp [wordPoint]
  | cons v w ih => rw [List.map_cons,wordPoint,wordPoint,ih,map_mul,act]

theorem stretch_cubics (ht : 0 < t) {s : ℚ} {y : L} (hy : y ∈ cubics H f s) :
    e.logHom e δ cont y = (r^3 * t^((s:ℝ)-3/2)) • y := by
  have he (v : V) : e.logHom e δ cont (i v) = i (stretch f r t v) :=
    e.exp.injective ((e.exp_logHom e δ cont _).trans (act v))
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l,m,n,x,v,w,hx,hv,hw,rfl,rfl⟩ := hy
    rw [H.tensor_eval,ExpChart.logHom_ad H.smooth H.smooth,ExpChart.logHom_ad H.smooth H.smooth,
      he,he,he,stretch_layer f hx,stretch_layer f hv,stretch_layer f hw,← side_triple ht]
    simp only [map_smul,smul_apply,smul_smul]
    congr 1
    ring
  | zero => rw [map_zero,smul_zero]
  | add _ _ _ _ h k => rw [map_add,h,k,smul_add]
  | smul a _ _ h => rw [map_smul,h,smul_comm a]

end QINilpotent.PaperI.Geometry
