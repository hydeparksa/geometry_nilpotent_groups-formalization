module

public import QINilpotent.PaperI.PowerList.Boxes

/-! The long letter is indexed by none. Its fresh quotient bound is used only in the second level of the chain. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {G L ι : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {w : ι → L}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ L] {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) [Fintype ι] (v : Basis (Option ι) ℝ V)
variable {Ω U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup U] [Module ℝ U] {S : Action G (Hilbert μ)}
    {m : Option ι → U} {T : Triple U ℝ} {u : Dual ℝ U → G → Hilbert μ}
    {σ : DyadicLaw G} {D E : Submodule ℝ U} {ε : ℝ}
    (sys : System S e (fun j => i (v j)) m T u)

noncomputable def slowLengths (ε : ℝ) : Option ι → ℝ
  | none => 1
  | some _ => 1-ε

omit [Fintype ι] in
theorem slow_positive (h : ε < 1/10) : ∀ j : Option ι, 0 < slowLengths ε j := by
  rintro (_|j) <;> simp only [slowLengths] <;> linarith

structure SlowRays (e : ExpChart G L) (w : Option ι → L) (m : Option ι → U)
    (T : Triple U ℝ) (u : Dual ℝ U → G → Hilbert μ)
    (D E : Submodule ℝ U) (ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε < 1/10
  last : Vanishes T ⊤ D D
  common : E ≤ T.common
  long : m none ∈ D
  raw : ∀ l j, RayPower e (fun x p => size p (u l x)) (w j) 1
  off : ∀ l ∈ D.dualAnnihilator, ∀ j,
    RayPower e (fun x p => size p (u l x)) (w j) (1-5*ε)
  second : ∀ l ∈ E.dualAnnihilator,
    RayPower e (fun x p => size p (u l x)) (w none) (1-5*ε)

variable (rays : SlowRays e (fun j => i (v j)) m T u D E ε)
    (letters : Letters σ e (fun j => i (v j)) (slowLengths ε))

include H rays letters in
theorem System.slow : Slow sys.R σ D E ε := by
  have ha (j : Option ι) : slowLengths ε j ≤ 1 := by
    cases j <;> simp only [slowLengths] <;> linarith [rays.pos]
  have h₀ : 0 ≤ 1-5*ε := by linarith [rays.small]
  refine ⟨rays.pos,rays.small,rays.last,rays.common,?_,?_,?_⟩
  · exact sys.box H v letters zero_le_one fun l j =>
      ⟨1,by rw [mul_one]; exact ha j,rays.raw l j⟩
  · exact sys.quotient H v letters D h₀ fun l hl j =>
      ⟨_,mul_le_of_le_one_left h₀ (ha j),rays.off l hl j⟩
  · apply sys.quotient H v letters E (by linarith [rays.pos])
    rintro l hl (_|j)
    · exact ⟨1-5*ε,by rw [slowLengths,one_mul]; linarith [rays.pos],rays.second l hl⟩
    exact ⟨1,by rw [slowLengths,mul_one],rays.raw l _⟩

end QINilpotent.PaperI.Powers
