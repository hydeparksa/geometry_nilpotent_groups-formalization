module

public import QINilpotent.PaperI.TransportInner.Measured

/-! Choose three interior powers. Just one comparison on equal lists suffices for the strict bound below one third. This opens the two-thirds comparison and hence the height-zero equations. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {G L Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {N : Submodule ℝ L} {m : L →ₗ[ℝ] U} {f : Dual ℝ U → G → Hilbert μ}
    {c k : ℕ} {C : CentralFiltration e c}
    {D J K : Subgroup G} {s b t : ℝ} {d : U} {Y : L} {l : Dual ℝ U}

open Loops
variable (h : InnerLists C S N m T f k) (reg : e.matches J (region N m T))
    (cost : RadicalCosts T J (rowSize f) s b)
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    (red : Reduced T) (hd : Definite T d) (hy : Y ∈ N) (my : m Y = d)
    (len : ∀ l, Length J (rowSize f l))
variable (full : e.matches D N) (pass : e.matches K (passiveRegion N m T))
    (onto : ∀ x, ∃ X ∈ N, m X = x) (row : RowSize J (rowSize f))
    (regular : ∃ t : ℝ, 0 ≤ t ∧ t < 1/2 ∧ prices T D (rowSize f) t)
    (passive : ∃ a : ℝ, 0 ≤ a ∧ a < 1/3 ∧ prices T K (rowSize f) a)
    (old : ∀ b : ℝ, 3/4 < b → ModPower J (rowSize f) T.common b)

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem subgroup_mono {A B : Submodule ℝ L} (a : e.matches D A) (b : e.matches J B)
    (le : A ≤ B) : D ≤ J := by
  intro g hg
  obtain ⟨x,rfl⟩ := e.exp.surjective g
  exact (b _).mpr (le ((a _).mp hg))

namespace InnerLists
include h reg red hd len full pass onto row regular passive old

theorem rates : Ordered.Rates T D J (rowSize f) := by
  obtain ⟨Y,hy,my⟩ := onto d
  obtain ⟨t,ht,ht',pt⟩ := regular
  obtain ⟨a,ha,ha',pa⟩ := passive
  obtain ⟨b,hb,hb'⟩ := exists_between (by linarith : 3/4 < 4/3-t)
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt ha'
    (show t+b-1 < 1/3 by linarith))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hs
  have sub : J ≤ D := subgroup_mono reg full inf_le_left
  have cost : RadicalCosts T J (rowSize f) t b :=
    ⟨ht,by linarith,fun l hl => (pt l hl).restrict sub,old b hb⟩
  have ps := h.restricted reg cost red hd hy my len
    (by linarith : t+b < 1+s) (ha.trans_lt h₁) (by linarith) ha h₁ pass pa
  exact ⟨⟨t,ht,ht',pt⟩,⟨s,(ha.trans h₁.le),hs',ps⟩,fun l hl z hz =>
    h.common reg red len full (ha.trans h₁.le) hs' ps ht ht' pt onto row hz l hl⟩

end InnerLists

end QINilpotent.PaperI.Transport
