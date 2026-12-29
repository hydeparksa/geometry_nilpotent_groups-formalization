module

public import QINilpotent.PaperI.CommutatorPower.Families

/-! Uniform word estimates for powers of one-parameter subgroups in the central series. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G : Type*} [Group G] {w : G → ℝ≥0∞ → ℝ} (l : Length ⊤ w)
variable {L : Type*} [TopologicalSpace G] [IsTopologicalGroup G] [NormedAddCommGroup L]
    [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)
    [FiniteDimensional ℝ L] (raw : ∀ X, RayPower e w X 1)

include l raw

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem Length.linear_lines (X : L) : Families.Lines e l.linear (fun t : ℝ => t • X) := by
  intro a
  obtain ⟨K,hK,hh⟩ := raw (a • X)
  refine ⟨K,hK,fun R hr t ht p hp he => ?_⟩
  have hb := hh _ hr _ ht p hp he
  rwa [smul_comm t a,Real.rpow_one] at hb

include C in
theorem Length.weighted (i : ℕ) {X : L} (hX : X ∈ series C i) :
    Families.Lines e l.linear (fun t : ℝ => t^(i+1) • X) := by
  induction i generalizing X with
  | zero => simpa using l.linear_lines raw X
  | succ i ih =>
    rw [series_succ] at hX
    induction hX using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨u,v,hv,rfl⟩ := ha
      have hh := (l.linear_lines raw u).ad C (ih hv)
      convert hh using 1
      funext t
      change _ = e.ad (t • u) (t^(i+1) • v)
      simp [pow_succ,smul_smul]
    | zero => intro a; simp [e.zero,← Pi.one_def]
    | add a b _ _ ha hb =>
      simpa only [smul_add,Pi.add_def] using ha.add C hb
    | smul a b _ hb =>
      convert hb.smul a using 1
      funext t
      exact smul_comm _ _ _

end QINilpotent.PaperI.Scaling
