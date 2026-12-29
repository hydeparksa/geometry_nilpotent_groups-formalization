module

public import QINilpotent.PaperI.AuditAngular.Mean

/-! Closedness and dense range turn the coarse inverse bound into existence of primitives on every invariant subspace of a band. -/
@[expose] public section
namespace QINilpotent.PaperI.Angular
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

open Threshold Frequency Real
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} {Y : L} {x y z : E}
    {p r s : ℝ}
variable [CompleteSpace E] {hS : S.Strong} {M V : Space S}

def Gap (e : ExpChart G L) (S : Action G E) (Y : L) (V : Space S) :=
  ∃ K : ℝ, 0 < K ∧ ∀ x ∈ V.W, ∀ y, S.HasD e Y x y → ‖x‖ ≤ K * ‖y‖

theorem band_gap (B : Band hS e M Y r) (hr : 0 < r) : Gap e S Y B.piece :=
  ⟨_,mul_pos factor_pos hr,fun _ hx _ d => B.inverse hr hx d⟩

omit [CompleteSpace E] in
theorem Gap.sub (g : Gap e S Y M) (h : V.W ≤ M.W) : Gap e S Y V := by
  obtain ⟨K,hK,b⟩ := g
  exact ⟨K,hK,fun x hx => b x (h hx)⟩

theorem Gap.primitive (g : Gap e S Y V) (hS : S.Strong) (hx : x ∈ V.W) :
    ∃ y ∈ V.W, S.HasD e Y y x := by
  obtain ⟨K,hK,a⟩ := g
  have fixed (v) (hv : v ∈ V.W) (h : ∀ t : ℝ, S.T (e.exp (t • Y)) v = v) : v = 0 := by
    have d : S.HasD e Y v 0 := by
      unfold Action.HasD
      simp only [h]
      exact hasDerivAt_const _ _
    have b := a v hv 0 d
    rwa [norm_zero,mul_zero,norm_le_zero_iff] at b
  have b : x ∈ closure (slopes e S Y : Set E) := Frequency.dense hS fixed hx
  obtain ⟨w,hw,t⟩ := mem_closure_iff_seq_limit.mp b
  choose v d using (show ∀ n, ∃ v, S.HasD e Y v (w n) from hw)
  have tx : Tendsto (fun n => V.P (w n)) atTop (𝓝 x) := by
    simpa only [V.eq hx,Function.comp_def] using (V.P.continuous.tendsto x).comp t
  have c : CauchySeq (fun n => V.P (v n)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp tx.cauchySeq _ (div_pos hε hK)
    refine ⟨N,fun i hi j hj => ?_⟩
    have h := (lt_div_iff₀' hK).mp (hN i hi j hj)
    rw [dist_eq_norm] at h ⊢
    exact (a _ (V.W.sub_mem (V.mem _) (V.mem _)) _
      (((d i).proj V).sub ((d j).proj V))).trans_lt h
  obtain ⟨y,ty⟩ := cauchySeq_tendsto_of_complete c
  exact ⟨y,V.closed.mem_of_tendsto ty (Eventually.of_forall fun _ => V.mem _),
    closed_derivative hS (fun i => (d i).proj V) ty tx⟩

omit [CompleteSpace E] in
theorem zero_derivative (d : S.HasD e Y (0:E) x) : x = 0 :=
  HasDerivAt.unique d (Action.HasD.zero _)

omit [CompleteSpace E] in
def ratios (e : ExpChart G L) (S : Action G E) (Y : L) (V : Space S) : Set ℝ :=
  {u | ∃ x ∈ V.W, ∃ y, S.HasD e Y x y ∧ ‖y‖ = 1 ∧ ‖x‖ = u}

omit [CompleteSpace E] in
theorem ratio (hx : x ∈ V.W) (d : S.HasD e Y x y) (hy : y ≠ 0) :
    ‖x‖ / ‖y‖ ∈ ratios e S Y V := by
  have h := norm_pos_iff.mpr hy
  refine ⟨_,V.W.smul_mem ‖y‖⁻¹ hx,_,d.smul _,?_,?_⟩ <;>
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  · exact inv_mul_cancel₀ h.ne'
  rw [div_eq_inv_mul]

omit [CompleteSpace E] in
theorem Gap.bounded (g : Gap e S Y V) : BddAbove (ratios e S Y V) := by
  obtain ⟨K,_,a⟩ := g
  refine ⟨K,?_⟩
  rintro _ ⟨x,hx,y,d,hy,rfl⟩
  simpa only [hy,mul_one] using a x hx y d

omit [CompleteSpace E] in
theorem Gap.best (g : Gap e S Y V) (hx : x ∈ V.W) (d : S.HasD e Y x y) :
    ‖x‖ ≤ sSup (ratios e S Y V) * ‖y‖ := by
  by_cases hy : y = 0
  · obtain ⟨_,_,a⟩ := g
    simpa only [hy,norm_zero,mul_zero] using a x hx y d
  exact (div_le_iff₀ (norm_pos_iff.mpr hy)).mp (le_csSup g.bounded (ratio hx d hy))

end QINilpotent.PaperI.Angular
