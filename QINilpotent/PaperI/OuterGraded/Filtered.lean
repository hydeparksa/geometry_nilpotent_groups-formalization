module

public import QINilpotent.PaperI.InnerScaling.Theorem

/-! Derivations preserve the intrinsic lower central series. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C) {T : L →ₗ[ℝ] L}

def Derives (e : ExpChart G L) (T : L →ₗ[ℝ] L) :=
  ∀ x y, T (e.ad x y) = e.ad (T x) y + e.ad x (T y)

theorem Derives.preserves (h : Derives e T) (C : CentralFiltration e c) {i : ℕ} {x : L}
    (hx : x ∈ series C i) : T x ∈ series C i := by
  induction i generalizing x with
  | zero => exact Submodule.mem_top
  | succ i ih =>
    rw [series_succ] at hx
    induction hx using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨u,v,hv,rfl⟩ := ha
      rw [h]
      exact Submodule.add_mem _ ((intrinsic C).lower _ hv) ((intrinsic C).lower _ (ih hv))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
    | smul a b _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem Derives.project (h : Derives e T) {i : ℕ} {x : L} (hx : x ∈ series C i) :
    P.pr i (T (P.pr i x)) = P.pr i (T x) := by
  rw [P.pr_apply i x,P.fix hx,map_sub,map_sub,P.kill (Nat.lt_succ_self _)
    (h.preserves C (P.mem (i+1) x)),sub_zero]

end QINilpotent.PaperI.Scaling
