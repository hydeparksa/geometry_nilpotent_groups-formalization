module

public import QINilpotent.PaperI.ReturnCost.Differences

/-! High powers of a finite difference along one flow are bounded by the corresponding derivative. Orthogonality then reduces the fixed-vector condition to its first power. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified OrthogonalAction)
open PaperII.OrthogonalAction (diff)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)
open scoped CompactlySupported

variable {G L V ι : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {φ ψ : Kernel e} {m : ℕ}
variable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}
variable {v : L} {t : ℝ} {u : ℕ → Hilbert μ}

theorem Generator.difference (h : Generator S e v x y) (t : ℝ) :
    ‖S.T (e.exp (t • v)) x - x‖ ≤ ‖y‖ * |t| := by
  let f (s : ℝ) := S.T (e.exp (s • v)) x
  have b (s : ℝ) (_ : s ∈ univ) : ‖deriv f s‖ ≤ ‖y‖ := by
    rw [(h.line s).deriv,S.norm]
  have z := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (h.line s).differentiableAt) b (mem_univ (0 : ℝ)) (mem_univ t)
  simpa only [zero_smul,e.zero,S.one,sub_zero,Real.norm_eq_abs] using z

theorem Generator.difference_power (h : Generator S e v x y) (t : ℝ) (m : ℕ) :
    Generator S e v (((S.T (e.exp (t • v)) - 1)^m) x)
      (((S.T (e.exp (t • v)) - 1)^m) y) := by
  let A := (S.T (e.exp (t • v)) - 1)^m
  have c (s : ℝ) : Commute (S.T (e.exp (t • v))) (S.T (e.exp (s • v))) := by
    rw [commute_iff_eq,← map_mul S.T,← map_mul S.T,← e.line,add_comm,e.line]
  have eq (s : ℝ) : S.T (e.exp (s • v)) (A x) = A (S.T (e.exp (s • v)) x) :=
    DFunLike.congr_fun (((c s).sub_left (Commute.one_left _)).pow_left m).eq.symm x
  change HasDerivAt (fun s : ℝ => S.T (e.exp (s • v)) (A x)) (A y) 0
  simp_rw [eq]
  exact A.hasFDerivAt.comp_hasDerivAt _ h

theorem difference_bound (h : ∀ b, Generator S e v (u b) (u (b+1))) (t : ℝ) (m : ℕ) :
    ‖((S.T (e.exp (t • v)) - 1)^m) (u 0)‖ ≤ ‖u m‖ * |t|^m := by
  induction m generalizing u with
  | zero => rw [pow_zero,pow_zero,mul_one]; exact le_rfl
  | succ m ih =>
    rw [pow_succ',pow_succ,← mul_assoc]
    exact (((h 0).difference_power t m).difference t).trans
      (mul_le_mul_of_nonneg_right (ih (u := fun k => u (k+1)) (fun k => h (k+1))) (abs_nonneg _))

omit [MetricSpace G] in
theorem delta_first {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Action G E} {g : G} {z : E} (h : A.T g (A.T g z-z) = A.T g z-z) :
    A.T g z = z := by
  have e : ⟪A.T g z-z,A.T g z-z⟫ = 0 := by
    rw [inner_sub_left,← h,A.iso,h,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp e)

omit [MetricSpace G] in
theorem delta_power {g : G} {m : ℕ} (h : ((S.T g - 1)^m) x = 0) : S.T g x = x := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero] at h
    change x = 0 at h
    rw [h,map_zero]
  | succ m ih =>
    rw [pow_succ] at h
    exact delta_first (ih (x := S.T g x-x) h)

theorem difference_limit {z : ℕ → ℕ → Hilbert μ}
    (h : ∀ n b, Generator S e v (z n b) (z n (b+1)))
    (hx : Tendsto (fun n => z n 0) atTop (𝓝 x))
    (hm : Tendsto (fun n => z n m) atTop (𝓝 0)) (t : ℝ) :
    S.T (e.exp (t • v)) x = x := by
  let A := (S.T (e.exp (t • v)) - 1)^m
  have b : Tendsto (fun n => A (z n 0)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => difference_bound (h n) t m) (by
      simpa only [norm_zero,zero_mul] using hm.norm.mul_const (|t|^m))
  exact delta_power (m := m) (tendsto_nhds_unique (A.continuous.tendsto _ |>.comp hx) b)

end QINilpotent.PaperI.Returns
