module

public import QINilpotent.PaperI.LoopWord.Cost

/-! A fixed compact segment of the free bracket can be read with unbalanced scales on the two generators. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {e : ExpChart G L}
    {X Y : L} {N : Submodule ℝ L} {J : Subgroup G} {w : G → ℝ≥0∞ → ℝ} {a s t δ : ℝ}
    {n : ℕ} (C : CentralFiltration e n) (m : e.matches J N) (len : Length J w)

include C m len
set_option maxHeartbeats 600000 in
theorem unbalanced (hX : X ∈ N) (hY : Y ∈ N)
    (hδ : δ ∈ Icc (0:ℝ) 1) (hx : RayPower e w X t) (hy : RayPower e w Y s)
    (ht : δ*t ≤ a) (hs : (1-δ)*s ≤ a) : RayPower e w (e.ad X Y) a := by
  let F := Geometry.Free.model (Bool → ℝ) (Nat.succ_pos n)
  let v := Pi.basisFun ℝ Bool
  let Z := F.e.ad (F.i (v true)) (F.i (v false))
  let path (t : ℝ) := F.e.exp (t • Z)
  have hc : Continuous path := F.e.exp.continuous.comp (continuous_id.smul continuous_const)
  obtain ⟨k,hk⟩ := steps_compact_box F.H v
    (isCompact_Icc.image hc : IsCompact (path '' Icc (-1) 1))
  let x (R : ℝ) (j : Bool) := cond j (R^δ • X) (R^(1-δ) • Y)
  let r (R : ℝ) := F.hom C (Nat.le_succ n) (v.constr ℝ (x R))
  have into (R : ℝ) : ∀ g, r R g ∈ J := by
    refine Powers.hom_in F.H v (F.letter C (Nat.le_succ n) v (x R)) m ?_
    rintro (_|_)
    · exact N.smul_mem _ hY
    exact N.smul_mem _ hX
  have space (R t : ℝ) :
      r R (F.e.exp (t • F.i (v true))) = e.exp ((t*R^δ) • X) := by
    unfold r
    rw [F.letter C (Nat.le_succ n) v (x R),← smul_smul]
    rfl
  have time (R t : ℝ) :
      r R (F.e.exp (t • F.i (v false))) = e.exp ((t*R^(1-δ)) • Y) := by
    unfold r
    rw [F.letter C (Nat.le_succ n) v (x R),← smul_smul]
    rfl
  obtain ⟨B,hB,h⟩ := word_cost (d := F.e) (v := fun j => F.i (v j)) len r into space time hδ hx hy ht hs k
  refine ⟨B,hB,fun R hR u hu => ?_⟩
  have hr : 0 < R := by linarith
  have hm : u/R ∈ Icc (-1:ℝ) 1 := by
    rw [Set.mem_Icc,← abs_le,abs_div,abs_of_pos hr]
    exact (div_le_one hr).mpr hu
  have he : r R (path (u/R)) = e.exp (u • e.ad X Y) := by
    unfold r path Z
    rw [← F.exp_linear,map_smul,F.linear_ad,F.linear_lift,F.linear_lift,
      v.constr_basis,v.constr_basis]
    simp only [x,Bool.cond_true,Bool.cond_false,map_smul]
    change e.exp ((u/R) • R^(1-δ) • R^δ • e.ad X Y) = _
    rw [smul_smul (R^(1-δ)) (R^δ),← Real.rpow_add hr,sub_add_cancel,Real.rpow_one,
      smul_smul,div_mul_cancel₀ _ hr.ne']
  rw [← he]
  exact h R hR _ (hk (mem_image_of_mem path hm))

end QINilpotent.PaperI.Loops
