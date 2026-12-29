module

public import QINilpotent.PaperI.RelativeGauge.Sums

/-! An orbit with constant derivatives modulo a subspace is constant modulo that subspace. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d}
variable {x y : Ω → M} {α β : L →ₗ[ℝ] Values M (Hilbert μ)}
    {N J : Submodule ℝ M}
variable {p q : Values M (Hilbert μ)} {T : Spatial S} (hS : Stationary S)

include hS

theorem row_fixed (hp : Realises p x) (hq : Realises q y) {a : L}
    (hv : Rate μ (fun t ω => x (T.shift (e.exp (t • a)) ω)) x y)
    (l : Dual ℝ M) {c : M} (h : ∀ᵐ ω ∂μ, l (y ω) = l c) :
    S.HasD e a (p l) 0 := by
  have hd := gauge_graph hp hq hv
  have hz : l c = 0 := by
    have hh := mean_mem (N := LinearMap.ker l) (hq.sub (ones_real c)) (by
      filter_upwards [h] with ω hw
      rw [LinearMap.mem_ker,map_sub,hw,sub_self])
    simpa only [map_sub,hS.D_zero hd,mean_const,LinearMap.mem_ker,map_zero,zero_sub,
      map_neg,neg_eq_zero] using hh
  have he : q l = 0 := by
    apply Lp.ext
    apply (hq l).trans
    apply EventuallyEq.trans _ (Lp.coeFn_zero ℝ 2 μ).symm
    exact h.mono fun _ hw => hw.trans hz
  simpa only [he] using hd l

theorem constant_mod (hp : Realises p x)
    (hv : ∀ a : L, ∃ y c, Rate μ (fun t ω => x (T.shift (e.exp (t • a)) ω)) x y ∧
      ∀ᵐ ω ∂μ, y ω - c ∈ N) : ∀ᵐ ω ∂μ, x ω - mean μ p ∈ N := by
  have he (l : Dual ℝ M) (hl : ∀ z ∈ N, l z = 0) : fluct p l = 0 := by
    have fix : p l ∈ (Space.fixed S ⊤).W := by
      refine (Space.mem_fixed _ _).mpr fun g _ => Cuts.Action.fixed_of_zero (e := e) ?_ g
      intro a
      obtain ⟨y,c,hv,hy⟩ := hv a
      obtain ⟨q,hq⟩ := (realise y (fun f => hv.velocity.linear f 2 (by simp))).exists
      apply row_fixed hS hp hq hv l (c := c)
      exact hy.mono fun ω hw => sub_eq_zero.mp (by rw [← map_sub]; exact hl _ hw)
    have one : ones μ ∈ (Space.fixed S ⊤).W := (Space.mem_fixed _ _).mpr fun g _ => hS.fixed g
    have mem : fluct p l ∈ (Space.fixed S ⊤).W := by
      rw [fluct_apply,LinearMap.sub_apply,simple_apply]
      exact Submodule.sub_mem _ fix (Submodule.smul_mem _ _ one)
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp (fluct_zero hS p l) _ mem)
  have heq : push N.mkQ (fluct p) = 0 := by
    apply LinearMap.ext
    intro f
    apply he
    intro z hz
    change f (N.mkQ z) = 0
    rw [show N.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero N).mpr hz,map_zero]
  have hr := (hp.sub (ones_real (mean μ p))).push N.mkQ
  rw [← fluct_apply,heq] at hr
  filter_upwards [hr.unique (rep_real _)] with ω hw
  apply (Submodule.Quotient.mk_eq_zero N).mp
  change N.mkQ _ = 0
  simpa [rep] using hw

end Cocycle

end QINilpotent.PaperI.Scaling
