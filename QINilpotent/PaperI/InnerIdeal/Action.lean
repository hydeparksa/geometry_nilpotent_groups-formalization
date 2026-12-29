module

public import QINilpotent.PaperI.InnerIdeal.Subgroups

/-! The outer action lowers a common finite flag. Invariant subspaces give normal subgroups. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {A : L →ₗ[ℝ] H} {U : Type*} [AddCommGroup U] [Module ℝ U]

namespace FirstMap
variable (h : FirstMap e A N) (V : Piece N (second N) U)
variable {c : ℕ} (C : CentralFiltration e c) [FiniteDimensional ℝ L]

def Stable (A : L →ₗ[ℝ] H) (V : Piece N (second N) U) (B : Submodule ℝ U) :=
  ∀ a v, v ∈ B → V.act A a v ∈ B

include h in
omit [FiniteDimensional ℝ L] in
theorem ideal_over {B : Submodule ℝ U} (hb : Stable A V B) : e.ideal (over A V B) := by
  intro a b hy
  refine ⟨h.ideal a hy.1,?_⟩
  change V.p (A (e.ad a b)) ∈ B
  rw [h.intertwine V a hy.1]
  exact hb a _ hy.2

omit [FiniteDimensional ℝ L] in
theorem product_lowers (l : List L) (v : U) :
    ∃ y ∈ N, y ∈ layer H l.length ∧ (l.map (V.act A)).prod v = V.p y := by
  induction l with
  | nil =>
    exact ⟨V.s v,V.mem _,by simp [layer,LieModule.lowerCentralSeries_zero],(V.inv v).symm⟩
  | cons a l ih =>
    obtain ⟨y,hy,hd,he⟩ := ih
    refine ⟨⁅A a,y⁆,N.lie_mem hy,?_,?_⟩
    · rw [List.length_cons,layer,LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hd
    · rw [List.map_cons,List.prod_cons,mul_apply_eq_comp,he,V.act_proj A _ _ hy]

omit [FiniteDimensional ℝ L] in
theorem products_zero [LieModule.IsNilpotent H H] (A : L →ₗ[ℝ] H) :
    ∃ k, ∀ l : List L, k ≤ l.length → (l.map (V.act A)).prod = 0 := by
  obtain ⟨k,hk⟩ := LieModule.IsNilpotent.nilpotent ℝ H H
  refine ⟨k,fun l hl => LinearMap.ext fun v => ?_⟩
  obtain ⟨y,_,hy,he⟩ := product_lowers (A := A) V l v
  have hh := LieModule.antitone_lowerCentralSeries ℝ H H hl hy
  rw [hk,LieSubmodule.mem_bot] at hh
  rw [he,hh,map_zero,LinearMap.zero_apply]

theorem normal_over {B : Submodule ℝ U} (hb : Stable A V B) : (h.DOver V C B).Normal :=
  C.normal (h.ideal_over V hb)

end FirstMap

end QINilpotent.PaperI.Mark
