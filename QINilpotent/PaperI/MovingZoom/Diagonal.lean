module

public import QINilpotent.PaperI.MovingZoom.Two

/-! Choose finitely many test points at each stage. The initial scale can then be enlarged until the zoomed scale tends to infinity. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)


variable {P Q} (Φ : Identification P Q)

open TopologicalSpace

variable {B : L ≃ M} {z : P.Point} {Φ : Identification P Q}
    {I : Type*} {l : Filter I} [l.NeBot] {t : I → ℝ} (ht : Tendsto t l (𝓝[>] 0))
    {F : I → G → H} {A J : ℝ≥0} (h : Cone P Q l t F A J B)
    (diff : PansuAt Φ B z)

include ht h diff

theorem PansuAt.diagonal (u : ℕ → L) :
    ∃ (R : ℕ → ℝ) (i : ℕ → I), Tendsto R atTop atTop ∧ ∀ n, ∀ j ≤ n,
      dist (logAt Q (R n) (rebased (F (i n)) (Cocycle.arg P (t (i n)) z.log)
        (e.exp (P.dil (R n) (u j))))) (Φ.map (u j)) < 1 / (n+1:ℝ) := by
  let g (i : I) := rebased (F i) (Cocycle.arg P (t i) z.log)
  let c (i : I) (r : ℝ) (x : L) := logAt Q r (g i (e.exp (P.dil r x)))
  have chooseScale (n : ℕ) : ∃ (R : ℝ) (i : I), (n:ℝ) ≤ R ∧
      ∀ j ≤ n, dist (c i R (u j)) (Φ.map (u j)) < 1 / (n+1:ℝ) := by
    let ε := 1 / (n+1:ℝ)
    have pos : 0 < ε := by unfold ε; positivity
    have d : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j ∈ Iic n, dist (zoom B z Q r (u j)) (Φ.map (u j)) < ε/2 :=
      (eventually_all_finite (finite_Iic n)).mpr fun j _ =>
        Metric.tendsto_nhds.mp (diff.limit (u j)) _ (half_pos pos)
    have rp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
    obtain ⟨r,p,hd⟩ := (rp.and d).exists
    have q : ∀ᶠ i in l, ∀ j ∈ Iic n,
        dist (c i ((t i)⁻¹*r) (u j)) (zoom B z Q r (u j)) < ε/2 :=
      (eventually_all_finite (finite_Iic n)).mpr fun j _ =>
        Metric.tendsto_nhds.mp (at_fixed_zoom ht h z r (u j)) _ (half_pos pos)
    obtain ⟨i,hi,hq⟩ := (((ht.inv_tendsto_nhdsGT_zero.atTop_mul_const p).eventually
      (eventually_ge_atTop (n:ℝ))).and q).exists
    refine ⟨_,i,hi,fun j hj => ?_⟩
    exact (dist_triangle _ (zoom B z Q r (u j)) _).trans_lt
      ((add_lt_add (hq j hj) (hd j hj)).trans_eq (add_halves ε))
  choose R i hr he using chooseScale
  exact ⟨R,i,tendsto_atTop_mono hr tendsto_natCast_atTop_atTop,he⟩

end QINilpotent.PaperI.Moving
