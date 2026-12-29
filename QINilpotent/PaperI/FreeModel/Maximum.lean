module

public import QINilpotent.PaperI.FreeModel.Abelian
public import QINilpotent.PaperI.FreeModel.Possible
public import QINilpotent.PaperI.FreeModel.Rank

/-! Choose a marking whose iterated brackets span as many dimensions
as possible. No lower bound on the number of generators is needed. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module PaperII
open scoped ContDiff

def Maximal (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (c n : ℕ) : Prop :=
  ∀ m, possible V c m → m ≤ n

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ}

theorem Maximal.bound {n : ℕ} (h : Maximal V c n) (C : CentralFiltration e c)
    (i : V →ₗ[ℝ] L) : finrank ℝ (algebraSpan e i) ≤ n :=
  h _ (possible_rank C i)

theorem maximum (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hc : 0 < c) : ∃ n, possible V c n ∧ Maximal V c n := by
  classical
  let b := ∑ j ∈ Finset.range c, finrank ℝ V ^ (j+1)
  have bound (m : ℕ) (hm : possible V c m) : m ≤ b := by
    obtain ⟨G,L,g,t,s,a,v,f,e,C,i,rfl⟩ := hm
    exact rank_span C i
  have ha := possible_rank (abelian V hc) LinearMap.id
  exact ⟨Nat.findGreatest (possible V c) b,Nat.findGreatest_spec (bound _ ha) ha,
    fun m hm => Nat.le_findGreatest (bound m hm) hm⟩

end QINilpotent.PaperI.Geometry.Free
