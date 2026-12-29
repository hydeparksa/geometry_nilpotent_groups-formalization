module

public import QINilpotent.PaperI.ListPeak.Basic

/-! Cutting a vector down to an event. This projection commutes with the
Bochner integral and works without any choice of joint representatives. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y z : Hilbert μ} {f g : ι → Hilbert μ} {s : Finset ι}

variable {A : Set Ω} (hA : NullMeasurableSet A μ)

noncomputable def piece (x : Hilbert μ) (hA : NullMeasurableSet A μ) : Hilbert μ :=
  ((Lp.memLp x).indicator hA).toLp _

theorem piece_ae (x : Hilbert μ) : ⇑(piece x hA) =ᵐ[μ] A.indicator x :=
  MemLp.coeFn_toLp _

noncomputable def onEvent (hA : NullMeasurableSet A μ) : Hilbert μ →L[ℝ] Hilbert μ :=
  let v : Hilbert μ →ₗ[ℝ] Hilbert μ := {
    toFun x := piece x hA
    map_add' x y := by
      apply Lp.ext
      filter_upwards [piece_ae hA (x+y),Lp.coeFn_add x y,piece_ae hA x,piece_ae hA y,
        Lp.coeFn_add (piece x hA) (piece y hA)] with ω e u a b k
      by_cases hw : ω ∈ A <;>
        simp only [e,k,Pi.add_apply,a,b,indicator,u,hw,ite_true,ite_false,add_zero]
    map_smul' c x := by
      apply Lp.ext
      filter_upwards [piece_ae hA (c • x),Lp.coeFn_smul c x,piece_ae hA x,
        Lp.coeFn_smul c (piece x hA)] with ω e u a b
      by_cases hw : ω ∈ A <;> simp [e,b,a,indicator,hw,u] }
  v.mkContinuous 1 (by
    intro x
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [piece_ae hA x] with ω e
    change ‖piece x hA ω‖ ≤ ‖x ω‖
    rw [e]
    exact norm_indicator_le_norm_self x ω)

theorem event_ae (x : Hilbert μ) : ⇑(onEvent hA x) =ᵐ[μ] A.indicator x :=
  piece_ae hA x

theorem event_nonneg (hx : 0 ≤ x) : 0 ≤ onEvent hA x := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [event_ae hA x,(Lp.coeFn_nonneg x).mpr hx] with ω e n
  by_cases hw : ω ∈ A <;> simp [e,hw,show 0 ≤ x ω from n]

theorem split_event (x : Hilbert μ) : onEvent hA.compl x + onEvent hA x = x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (onEvent hA.compl x) (onEvent hA x),event_ae hA.compl x,
    event_ae hA x] with ω e b c
  rw [e,Pi.add_apply,b,c]
  exact congrFun (indicator_compl_add_self A x) ω

theorem onEvent_moments (m : HasMoments μ (x : Ω → ℝ)) :
    HasMoments μ (onEvent hA x : Ω → ℝ) :=
  HasMoments.congr (f := A.indicator x) (fun p ht => (m p ht).indicator hA) (event_ae hA x).symm

theorem norm_sq_eq (x : Hilbert μ) : ‖x‖ ^ 2 = ∫ ω, x ω ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,pow_two]

theorem norm_event_sq (x : Hilbert μ) : ‖onEvent hA x‖ ^ 2 = ∫ ω in A, x ω ^ 2 ∂μ := by
  rw [norm_sq_eq,← integral_indicator₀ hA]
  apply integral_congr_ae
  filter_upwards [event_ae hA x] with ω e
  by_cases hw : ω ∈ A <;> simp [e,hw]

end QINilpotent.PaperI.Transfer
