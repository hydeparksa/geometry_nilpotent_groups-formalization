module

public import QINilpotent.PaperII.SymbolTestRigidity.Theorem
public import QINilpotent.PaperII.SymbolLossStatement.Basic

/-! Weights of a generating relation, with the transpose convention for the dual action. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolLoss
open SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {g : Generated (fullGroup H.horizontal) Y μ}

/-- The second cohomology class corresponding to a relation of loss δ has
this weight after the transpose twist. -/
noncomputable def label (q : ℕ) (μ δ : T →ₗ[ℝ] ℝ) : T →ₗ[ℝ] ℝ := q • μ - δ

omit [FiniteDimensional ℝ V] in
theorem label_apply (q : ℕ) (μ δ : T →ₗ[ℝ] ℝ) (Z : T) :
    label q μ δ Z = q * μ Z - δ Z := by
  rw [label,LinearMap.sub_apply,LinearMap.smul_apply,nsmul_eq_mul]

omit [FiniteDimensional ℝ V] in
theorem label_inj (q : ℕ) (μ : T →ₗ[ℝ] ℝ) : Function.Injective (label q μ) :=
  fun _ _ h => sub_right_inj.mp h

def NontrivialOn (R : Cohomology H 1 q M) (r : M) :=
  ∃ X ∈ derived (alg (fullGroup H.horizontal)), R.ρ.d X r ≠ 0

def Killed (R : Cohomology H 1 q M) (Y : T) (r : M) :=
  ∀ X ∈ raising (fullGroup H.horizontal) Y, R.ρ.d X r = 0

structure Peak (R : Cohomology H 1 q M) (Y : T) (μ δ : T →ₗ[ℝ] ℝ) (r : M) : Prop where
  wt : r ∈ weight (R.ρ.axis T) (label q μ δ)
  killed : Killed R Y r
  active : NontrivialOn R r

theorem NontrivialOn.ne (m : NontrivialOn R r) : r ≠ 0 := by
  obtain ⟨_,_,u⟩ := m
  exact fun e => u (by rw [e,map_zero])

theorem scaled (R : Cohomology H 1 q M) (g : Generated (fullGroup H.horizontal) Y μ)
    (Z : T) (t : ℝ) (r : M) :
    R.ρ.act (normal μ (t • Z)) r =
      Real.exp (-(q * (t * μ Z))) • R.ρ.act (flow Z.val t) r := by
  have eq : flow (t • Z).val 1 = flow Z.val t := by rw [flow,one_smul]; rfl
  let a := Real.exp (-μ (t • Z))
  have p := Real.exp_pos (-μ (t • Z))
  have h : R.ρ.act (a • (1 : V →L[ℝ] V)) = a^q • 1 := by
    obtain ⟨b,hb,d⟩ := scalar_blocks H _ p
    have de := extend_dilation H p
    rw [← d] at de
    have hb' : Realises H b (D.linear e a) := de ▸ extend_realises H hb
    ext x
    obtain ⟨C,rfl⟩ := R.onto x
    unfold a
    rw [← d,← R.transform hb']
    change R.cls _ = a^q • R.cls C
    rw [← map_smul]
    apply congrArg R.cls
    apply Subtype.ext
    exact ContinuousLinearMap.ext (C.property.2 a p)
  rw [normal,eq,← one_mul (flow Z.val t),← smul_mul_assoc,
    R.ρ.mul (scalar_blocks H _ p) (g.closed.line (g.torus.le Z.property) _),h,
    smul_mul_assoc,one_mul,smul_apply]
  congr 1
  unfold a
  rw [map_smul,smul_eq_mul,← Real.exp_natCast_mul,mul_neg]

theorem loss_eigen (g : Generated (fullGroup H.horizontal) Y μ) :
    r ∈ weight (R.ρ.axis T) (label q μ δ) ↔
      ∀ Z : T, R.ρ.act (normal μ Z) r = Real.exp (-δ Z) • r := by
  constructor
  · intro h Z
    have t := scaled R g Z 1 r
    rw [one_smul,R.ρ.eigen g.closed (g.torus.le Z.property) (mem_weight_rep.mp h Z),
      smul_smul,← Real.exp_add,label_apply,one_mul,one_mul] at t
    rw [t]
    congr 2
    ring
  intro t
  apply mem_weight_rep.mpr
  intro Z
  have f (s : ℝ) : R.ρ.act (flow Z.val s) r = Real.exp (s * label q μ δ Z) • r := by
    apply smul_right_injective _ (Real.exp_pos (-(q * (s * μ Z)))).ne'
    dsimp only
    rw [← scaled R g,t,smul_smul,← Real.exp_add,label_apply,map_smul,smul_eq_mul]
    congr 2
    ring
  have h := Detection.vector_deriv R.ρ Z.val r
  simp_rw [f] at h
  have z := (((hasDerivAt_id' (0:ℝ)).mul_const (label q μ δ Z)).exp).smul_const r
  simpa only [zero_mul,Real.exp_zero,one_mul,mul_one] using h.unique z

theorem class_weight (g : Generated (fullGroup H.horizontal) Y μ)
    (t : Pure H μ q δ B₂) (a : Cycle e B₂) :
    R.cls ⟨B₂,a,t.1⟩ ∈ weight (R.ρ.axis T) (label q μ δ) := by
  obtain ⟨P⟩ := projection g.polar (kernel_stable H 1)
  apply (loss_eigen g).mpr
  intro Z
  rw [← R.project_on P (show B₂ ∈ cycles e D 1 q from ⟨a,t.1⟩),← R.project_op P (normal_mem g Z),show pushChain (extend H (normal μ Z)) _ B₂ = _ from t.2 Z,
    map_smul]

end SymbolLoss

end QINilpotent.PaperII
