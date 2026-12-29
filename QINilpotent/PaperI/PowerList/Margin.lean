module

public import QINilpotent.PaperI.PowerList.Bounds

/-! Two strict powers give a single positive margin for the two quotients. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {G L U : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {c : ℕ} {C : CentralFiltration e c} {J K : Subgroup G} [AddCommGroup U] [Module ℝ U]
    {D E : Submodule ℝ U} {w : Dual ℝ U → G → ℝ≥0∞ → ℝ}
    (b : Bounds C J K D E w)

namespace Bounds

include b in
theorem margin :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/10 ∧
      ModPower J w D (1-5*ε) ∧ ModPower K w E (1-5*ε) := by
  obtain ⟨p,hp,hp₁,f⟩ := b.first
  obtain ⟨q,hq,hq₁,g⟩ := b.second
  let ε := (1-max p q)/20
  have hm := max_lt hp₁ hq₁
  have ha := le_max_left p q
  have hb := le_max_right p q
  refine ⟨ε,by unfold ε; linarith,by unfold ε; linarith,?_,?_⟩
  · exact fun l hl => (f l hl).raise (by unfold ε; linarith)
  exact fun l hl => (g l hl).raise (by unfold ε; linarith)

end Bounds

variable {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} (W : Free.Model P k) (v : Basis (Option ι) ℝ P) (X : Option ι → L)
    (lc : c ≤ k) [FiniteDimensional ℝ L]
    {T : Triple U ℝ} {m : Option ι → U} {N N' : Submodule ℝ L}
    {u : Dual ℝ U → G → Hilbert μ}

include b in
theorem Bounds.slow (hw : ∀ l x p, w l x p = size p (u l x)) (h : e.matches J N)
    (h' : e.matches K N') (hx : ∀ j, X j ∈ N) (hx' : X none ∈ N')
    (last : Vanishes T ⊤ D D) (common : E ≤ T.common) (hy : m none ∈ D) :
    ∃ ε : ℝ, SlowRays W.e (fun j => W.i (v j)) m T
      (fun l g => u l (W.hom C lc (v.constr ℝ X) g)) D E ε := by
  obtain ⟨ε,hε,hs,f,g⟩ := b.margin
  have hp : 0 ≤ 1-5*ε := by linarith
  have rw' := funext fun l => funext fun x => funext fun p => hw l x p
  subst w
  refine ⟨ε,hε,hs,last,common,hy,?_,?_,?_⟩
  · exact fun l j => (power_on_letter C W v X lc j).mpr (b.raw l _)
  · exact fun l hl j => (power_on_letter C W v X lc j).mpr ((f l hl).ray h (hx j) hp)
  exact fun l hl => (power_on_letter C W v X lc none).mpr ((g l hl).ray h' hx' hp)

end QINilpotent.PaperI.Powers
