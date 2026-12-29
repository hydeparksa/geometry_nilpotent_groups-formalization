module

public import QINilpotent.PaperI.TransportCost.Bilinear
public import QINilpotent.PaperI.TransportCost.Approx

/-! The conditional area of short pairs is intrinsic. It is the same for every sequence of approximate primitives. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {J : Subgroup G} [J.Normal]
    {X Y : L} (P : Spatial S) (strong : S.Strong) (law : smoothLaw e)
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {x y z : Values U (Hilbert μ)} {B : U →ₗ[ℝ] Dual ℝ U}
    {u v : ℕ → Values U (Hilbert μ)} {cost : Dual ℝ U → ℝ → Prop}

noncomputable def shortPairs (cost : Dual ℝ U → ℝ → Prop) : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U) :=
  Submodule.span ℝ {B | ∃ (l m : Dual ℝ U) (a b : ℝ), B = l.smulRight m ∧
    0 ≤ a ∧ 0 ≤ b ∧ cost l a ∧ cost m b ∧ a+b < 1}

structure Windows (e : ExpChart G L) (S : Action G (Hilbert μ)) (Y : L)
    (x : Values U (Hilbert μ)) (cost : Dual ℝ U → ℝ → Prop)
    (u : ℕ → Values U (Hilbert μ)) : Prop where
  good : Well x
  terms : ∀ n, Well (u n)
  approx : ∀ l a, 0 ≤ a → cost l a → Approx e S Y (x l) a (fun n => u n l)

variable [FiniteDimensional ℝ U]

namespace Windows

include P strong law

theorem limit (mem : ∀ t : ℝ, e.exp (t • Y) ∈ J) (h : Windows e S Y x cost u)
    (short : B ∈ shortPairs cost) :
    ∃ r, Good r ∧ ∀ v, Windows e S Y x cost v →
      Tendsto (fun n => Q S J (bi B (v n) x)) atTop (𝓝 r) := by
  induction short using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨l,m,a,b,rfl,ha,hb,c,d,lt⟩ := hB
    have hl := h.approx l a ha c
    have hm := h.approx m b hb d
    obtain ⟨r,j,k⟩ := hl.converges P strong law mem hm lt
    refine ⟨r,j,fun v hv => ?_⟩
    exact (hl.agree P strong law mem (hv.approx _ _ ha c) hm lt k).congr'
      (Eventually.of_forall fun n => by dsimp only; rw [bi_rank_one (hv.terms n) h.good])
  | zero =>
    refine ⟨0,Good.zero,fun v hv => ?_⟩
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
      dsimp only
      rw [bi_zero (hv.terms n) h.good,map_zero])
  | add B C _ _ hb hc =>
    obtain ⟨r,gr,lr⟩ := hb
    obtain ⟨s,gs,ls⟩ := hc
    exact ⟨r+s,gr.add gs,fun v hv => ((lr v hv).add (ls v hv)).congr'
      (Eventually.of_forall fun n => by dsimp only; rw [bi_add (hv.terms n) h.good,map_add])⟩
  | smul a B _ hb =>
    obtain ⟨r,gr,lr⟩ := hb
    exact ⟨a • r,gr.smul a, fun v hv => ((lr v hv).const_smul a).congr'
      (Eventually.of_forall fun n => by dsimp only; rw [bi_smul (hv.terms n) h.good,map_smul])⟩

theorem correction (mem : ∀ t : ℝ, e.exp (t • Y) ∈ J) (h : Windows e S Y x cost u)
    (short : B ∈ shortPairs cost) (hy : Well y) (hz : Well z)
    (der : ∀ l, S.HasD e Y (y l) (z l)) :
    Tendsto (fun n => Q S J (bi B (u n) z)) atTop (𝓝 (-Q S J (bi B x y))) := by
  induction short using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨l,m,a,b,rfl,ha,hb,c,_,lt⟩ := hB
    have hl := h.approx l a ha c
    obtain ⟨d,k,w⟩ := hl.error
    have hv := ((k.product (Charge.fixed (hy m) le_rfl)).q P J).vanishes (by linarith)
    have ht := hv.sub (tendsto_const_nhds (x := Q S J (product (x l) (y m))))
    rw [zero_sub] at ht
    rw [bi_rank_one h.good hy]
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    have hd : Good (d n) := by simpa only [sub_sub_cancel] using hl.good.sub (k.good n)
    rw [bi_rank_one (h.terms n) hz,ibp P strong law mem (h.terms n l).all hd.all
      (hy m).all (hz m).all (w n) (der m)]
    rw [product_comm,product_sub (hy m).all hl.good.all hd.all,map_sub,
      product_comm (y m),product_comm (y m)]
    abel
  | zero =>
    rw [bi_zero h.good hy,map_zero,neg_zero]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
      dsimp only
      rw [bi_zero (h.terms n) hz,map_zero])
  | add B C _ _ hb hc =>
    rw [bi_add h.good hy,map_add,neg_add]
    exact (hb.add hc).congr' (Eventually.of_forall fun n => by
      dsimp only
      rw [bi_add (h.terms n) hz,map_add])
  | smul a B _ hb =>
    rw [bi_smul h.good hy,map_smul,← smul_neg]
    exact (hb.const_smul a).congr' (Eventually.of_forall fun n => by
      dsimp only
      rw [bi_smul (h.terms n) hz,map_smul])

end Windows

end QINilpotent.PaperI.Transport
