module

public import QINilpotent.PaperI.AuditAngular.Bands

/-! The standard flag projections increase at every integer scale. On each summand the primitive has norm at most the exact inverse angular threshold. -/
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

theorem included (B : Band hS e M Y r) (A : Band hS e M Y s)
    (hr : 0 < r) (lt : r < s) : B.piece.W ≤ A.piece.W := by
  intro u hu
  let V := B.piece.meet A.piece.perp
  have b : A.piece.P u ∈ B.piece.W := by
    refine B.stable A.piece.P ?_ (fun _ _ => A.sub (A.piece.mem _)) hu
    exact ContinuousLinearMap.ext fun _ => (mean_comm hS A.piece).symm
  have h : u - A.piece.P u ∈ V.W := ⟨B.piece.W.sub_mem hu b,A.piece.rest _⟩
  have he : u - A.piece.P u = 0 := by
    by_contra ht
    obtain ⟨p,hp⟩ := active ((band_gap B hr).sub (V := V) inf_le_left) hS h ht
    have low := hp.lower (hr.trans lt) (fun x hx => A.below x (B.sub hx.1) hx.2)
    have high := hp.upper hr (fun x hx => B.above x hx.1)
    exact (not_le_of_gt lt) (low.trans high)
  exact (sub_eq_zero.mp he).symm ▸ A.piece.mem u

theorem primitive (B : Band hS e M Y r) (hr : 0 < r) (hx : x ∈ B.piece.W) :
    ∃! y, y ∈ B.piece.W ∧ S.HasD e Y y x ∧ ‖y‖ ≤ r * ‖x‖ := by
  obtain ⟨y,hy,d⟩ := (band_gap B hr).primitive hS hx
  refine ⟨y,⟨hy,d,inverse B hr hy d⟩,?_⟩
  rintro z ⟨hz,t,_⟩
  have a := inverse B hr (B.piece.W.sub_mem hz hy) (t.sub d)
  rwa [sub_self,norm_zero,mul_zero,norm_le_zero_iff,sub_eq_zero] at a

variable {ι : Type*} [Fintype ι] (F : Flag e S ι) (hS : S.Strong)

theorem monotone : Monotone fun j => (F.cuts hS j).W := by
  intro j k h x hx
  rw [← (F.cuts hS j).eq hx,F.proj]
  refine Submodule.sum_mem _ (fun i _ => F.below hS k i ?_)
  have le : radius j ≤ radius k := max_le_max le_rfl (Nat.cast_le.mpr h)
  rcases le.eq_or_lt with he|hl
  · have hm := (F.band hS j i).piece.mem x
    let B (r : ℝ) : Space S := (Classical.choice (band_exists hS (F.central i) r)).piece
    have eq : (F.band hS j i).piece = (F.band hS k i).piece := congrArg B he
    rw [eq] at hm ⊢
    exact hm
  exact included (F.band hS j i) (F.band hS k i) (radius_pos j) hl ((F.band hS j i).piece.mem x)

theorem flag_inverse (j : ℕ) (i : ι) (hx : x ∈ (F.M i).W) (d : S.HasD e (F.X i) x y) :
    ‖(F.cuts hS j).P x‖ ≤ radius j * ‖y‖ := by
  rw [F.single hS j i hx]
  have h := radius_pos j
  exact (inverse (F.band hS j i) h ((F.band hS j i).piece.mem _) (d.proj _)).trans
    (mul_le_mul_of_nonneg_left (proj_norm _ _) h.le)

end QINilpotent.PaperI.Angular
