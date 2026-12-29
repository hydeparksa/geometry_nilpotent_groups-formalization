module

public import QINilpotent.PaperII.SymbolTestHighest.Limit

/-! A contraction identity on homogeneous chains transfers invariance under the negative root groups to the limiting class. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
open NormedSpace
variable {X : V →L[ℝ] V}
variable {f : Frame H Y μ} {w : Chain L n →ₗ[ℝ] ℂ}
    {ξ : V →ₗ[ℝ] ℂ} {U : Chain L n →ₗ[ℝ] Bundle H} {m : ℝ}

theorem Single.eigen (h : Single H μ δ w) (f : Frame H Y μ) (Z : T) (B : Chain L n) :
    w (pushChain (toral H μ Z) n B) = Real.exp (-δ Z) • w B := by
  induction B using pure_induction f with
  | base j κ C b =>
    rw [b.2,map_smul]
    by_cases z : w C = 0
    · rw [z,smul_zero,smul_zero]
    rw [h b z]
  | zero => simp
  | add A B h k => rw [map_add,map_add,h,k,map_add,smul_add]
  | mul r B h => rw [map_smul,map_smul,h,map_smul,smul_comm]

theorem continuous_measure (w : Chain L n →ₗ[ℝ] ℂ) (B : Chain L n) :
    Continuous (fun A : L →L[ℝ] L => w (pushChain A n B)) := by
  let b := Module.finBasis ℝ (Form L n)
  have e (C : Chain L n) : C = ∑ j, C (b j) • (b.coord j).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro τ
    have d := congrArg C (b.sum_repr τ)
    rw [map_sum] at d
    simp only [map_smul,smul_eq_mul] at d
    rw [← d]
    change _ = (ContinuousLinearMap.apply ℝ ℝ τ) _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  have s (A : L →L[ℝ] L) : w (pushChain A n B) =
      ∑ j, (pushChain A n B) (b j) • w (b.coord j).toContinuousLinearMap := by
    conv => lhs; rw [e (pushChain A n B)]
    rw [map_sum]
    simp only [map_smul]
  simp_rw [s]
  refine continuous_finsetSum _ fun j _ => ?_
  have t : Continuous (fun A : L →L[ℝ] L => (pushChain A n B) (b j)) :=
    B.continuous.comp (smooth_pull (u := fun _ => b j) contDiff_const contDiff_id).continuous
  exact t.smul continuous_const

variable {g : Generated (fullGroup H.horizontal) Y μ}

theorem conjugate (Y : T) (μ : T →ₗ[ℝ] ℝ) (t : ℝ) (X : V →L[ℝ] V) :
    normal μ (t • Y) * exp X = exp (turn Y.val X t) * normal μ (t • Y) := by
  have e : flow (t • Y).val 1 = flow Y.val t := by rw [flow,one_smul]; rfl
  rw [normal,e,smul_mul_assoc,mul_smul_comm,exp_turn]

theorem measured_turn (g : Generated (fullGroup H.horizontal) Y μ) (f : Frame H Y μ)
    (h : Single H μ δ w) (a : X ∈ lowering (fullGroup H.horizontal) Y)
    (b : Pure H μ j κ C) (t : ℝ) :
    w (pushChain (extend H (exp X)) n C) =
      Real.exp (t*(δ Y - κ Y)) • w (pushChain (extend H (exp (turn Y.val X t))) n C) := by
  have mul {B} (y : B ∈ lowering (fullGroup H.horizontal) Y) :
      exp B ∈ operators (fullGroup H.horizontal) :=
    principal_sub _ (g.closed.exp_principal (raising_le _ _ y))
  have p := congrArg (extend H) (conjugate Y μ t X)
  rw [extend_mul H (normal_mem g (t • Y)) (mul a),
    extend_mul H (mul (turn_lower a t)) (normal_mem g (t • Y))] at p
  have q := congrArg (fun A => w (pushChain A n C)) p
  change w (pushChain (toral H μ (t • Y)) n (pushChain (extend H (exp X)) n C)) =
    w (pushChain (extend H (exp (turn Y.val X t))) n (pushChain (toral H μ (t • Y)) n C)) at q
  rw [h.eigen f,b.2,map_smul (pushChain _ _),map_smul w] at q
  apply smul_right_injective _ (Real.exp_pos (-δ (t • Y))).ne'
  dsimp only
  rw [q,smul_smul,← Real.exp_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  congr 2
  ring

end SymbolTest

end QINilpotent.PaperII
