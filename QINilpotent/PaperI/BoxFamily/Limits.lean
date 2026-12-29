module

public import QINilpotent.PaperI.BoxFamily.Maps

/-! The hypothesis on ordinary limits is uniform in every admissible choice of centres, radii and samples. -/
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
variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) {H} (U : Substitution H)

def Family.models (H : Stratified e D i c) (K : ℝ) :=
  ∀ {l : Filter ℕ} [l.NeBot] {R r : ℕ → ℝ} {ω : ℕ → Ω} {b : ℕ → G} {F : G → V},
    Tendsto R l atTop → (∀ᶠ n in l, M.range (R n) (ω n) (b n) (r n)) →
    (∀ x, Tendsto (fun n => M.ordinary D (ω n) (b n) (r n) x) l (𝓝 (F x))) →
    ∃ A, Model f H.horizontal K F A

noncomputable def aspect (t : ℝ) : G →* G := U.act (stretch f 1 t)

noncomputable def Family.box (ω : Ω) (b : G) (r t : ℝ) :=
  normalBox f (aspect f U t) t (M.ordinary D ω b r)

noncomputable def Family.error (ω : Ω) (b : G) (r t : ℝ) :=
  remainderMap f H.horizontal (M.box f U ω b r t)

omit [FiniteDimensional ℝ V] in
theorem aspect_act (t : ℝ) (v : V) :
    aspect f U t (H.horizontal.lift v) = H.horizontal.lift (stretch f 1 t v) :=
  U.lift _ _

omit [FiniteDimensional ℝ V] in
theorem aspect_cont (t : ℝ) : Continuous (aspect f U t) := U.cont _

end QINilpotent.PaperI.Geometry
