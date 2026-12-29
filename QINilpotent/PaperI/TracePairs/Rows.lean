module

public import QINilpotent.PaperI.TracePairs.Geometry

/-! Rows of prescribed cost, either on the entire list or on a single arm. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {B : Submodule ℝ U} {x y : U}
    {X Y : Submodule ℝ (Dual ℝ U)} {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Z Z' : L} {S : Action G (Hilbert μ)}
    {R : Powers.Potential S T} {A A' : Coefficients Ω U}
    {σ : DyadicLaw G} {a b d u v s t : ℝ} {l k : Dual ℝ U}

def OnBox (σ : DyadicLaw G) (R : Powers.Potential S T) (X : Submodule ℝ (Dual ℝ U)) (s : ℝ) :=
  ∀ l ∈ X, BoxCost s (sample σ (R.row l))

def OnArm (e : ExpChart G L) (R : Powers.Potential S T) (Z : L) (a : ℝ)
    (X : Submodule ℝ (Dual ℝ U)) (s : ℝ) :=
  ∀ l ∈ X, RayPower e (fun g p => size p (R.row l g)) Z (s/a)

theorem OnBox.raise (h : OnBox σ R X s) (hs : s ≤ t) : OnBox σ R X t :=
  fun l hl K hK => (h l hl K hK).raise hs

theorem OnArm.raise (h : OnArm e R Z a X s) (ha : 0 ≤ a) (hs : s ≤ t) :
    OnArm e R Z a X t :=
  fun l hl => (h l hl).raise (div_le_div_of_nonneg_right hs ha)

theorem OnBox.sub (h : OnBox σ R X s) (le : Y ≤ X) : OnBox σ R Y s :=
  fun l hl => h l (le hl)

theorem OnArm.sub (h : OnArm e R Z a X s) (le : Y ≤ X) : OnArm e R Z a Y s :=
  fun l hl => h l (le hl)

theorem OnBox.arm (h : OnBox σ R X s) (I : Letter e σ S Z a) (ha : 0 < a) (hs : 0 ≤ s) :
    OnArm e R Z a X s :=
  fun l hl => ray_of_box I (h l hl) ha (div_nonneg hs ha.le)
    (by rw [mul_div_cancel₀ _ ha.ne'])

theorem OnBox.sup (h : OnBox σ R X s) (j : OnBox σ R Y s) :
    OnBox σ R (X ⊔ Y) s := by
  intro l hl K hK
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hl
  refine ((h _ hx K hK).add (j _ hy K hK)).congr_ae ?_
  intro n g _
  let z := σ.act (n:ℤ) g
  filter_upwards [Lp.coeFn_add (R.row x z) (R.row y z),R.row_ae x z,R.row_ae y z,
    R.row_ae (x+y) z] with ω ho hp hq hr
  simp only [sample,ho,Pi.add_apply,hp,hq,hr,LinearMap.add_apply,z]

end QINilpotent.PaperI.Traces
