module

public import QINilpotent.PaperII.Crossing.Isolated

/-! A scalar coordinate increasing at unit speed along the lines
gives a transversal. The mixed map to this transversal and the test
level has isolated fibres wherever the crossing speed is non-zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Crossing
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Swept

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {P : Horizontal e D V} {F : G → G} {f : G → ℝ} {S U W : Set G}
    {v : V} {x y : G} {r s t d ε : ℝ} {k l C : ℝ≥0}
    {T : Set ℝ} {a : ℝ → G}

structure Coordinate (P : Horizontal e D V) (v : V) (t : G → ℝ) : Prop where
  cont : Continuous t
  along : ∀ x s, t (path P x v s) = t x + s

omit [IsTopologicalGroup G] in
theorem coordinate [FiniteDimensional ℝ V] (P : Horizontal e D V) (n : v ≠ 0) :
    ∃ t, Coordinate P v t := by
  obtain ⟨l,u⟩ := Module.Projective.exists_dual_ne_zero ℝ n
  let a := (l v)⁻¹ • l
  have t : a v = 1 := inv_mul_cancel₀ u
  refine ⟨a ∘ P.p,a.continuous_of_finiteDimensional.comp P.cont,fun x s => ?_⟩
  rw [Function.comp_apply,Function.comp_apply,path,P.add,Horizontal.lift,P.proj,
    map_add,map_smul,t,smul_eq_mul,mul_one]

variable {τ : G → ℝ}

def base (P : Horizontal e D V) (v : V) (τ : G → ℝ) (x : G) := path P x v (-(τ x))

def mixed (P : Horizontal e D V) (v : V) (τ : G → ℝ) (F : G → G) (f : G → ℝ) (x : G) :=
  (base P v τ (F x),f x)

theorem Coordinate.mixed_cont (c : Coordinate P v τ) (u : Continuous F) (b : Continuous f) :
    Continuous (mixed P v τ F f) :=
  (u.mul (e.exp.continuous.comp (((c.cont.comp u).neg).smul (continuous_const (y := P.incl v))))).prodMk b |>.congr
    (by intro x; simp [mixed,base,path,Horizontal.lift])

omit [IsTopologicalGroup G] in
theorem Coordinate.same (c : Coordinate P v τ) (x : G) (s : ℝ) :
    base P v τ (path P x v s) = base P v τ x := by
  rw [base,base,c.along,line_add,show s + -(τ x + s) = -τ x by abel]

omit [IsTopologicalGroup G] in
theorem same_line (h : base P v τ y = base P v τ x) :
    y = path P x v (τ y - τ x) := by
  rw [base,base] at h
  have t := congrArg (fun z => path P z v (τ y)) h
  simpa only [line_add,neg_add_cancel,line_zero,neg_add_eq_sub] using t

omit [IsTopologicalGroup G] in
theorem fibre (c : Coordinate P v τ) (u : Continuous F) (k : Fits F U W x)
    (o : IsOpen U) (h : Trace P v F f U x d) (n : d ≠ 0) :
    ∀ᶠ y in 𝓝 x, mixed P v τ F f y = mixed P v τ F f x → y = x := by
  obtain ⟨δ,p,t⟩ := h.turn n
  filter_upwards [o.mem_nhds k.source,(c.cont.comp u).continuousAt
    (ball_mem_nhds _ p)] with y m a z
  obtain ⟨b,e⟩ := Prod.mk.inj z
  have r := same_line b
  by_cases q : τ (F y) - τ (F x) = 0
  · rw [q,line_zero] at r
    obtain ⟨C,j⟩ := k.controls
    have d := j y m
    rw [r,dist_self,mul_zero] at d
    exact dist_le_zero.mp d
  rw [mem_preimage,mem_ball,Real.dist_eq] at a
  have w := t _ q a y m r
  rw [e,sub_self,zero_mul] at w
  exact False.elim (lt_irrefl _ w)

end QINilpotent.PaperII.Crossing
