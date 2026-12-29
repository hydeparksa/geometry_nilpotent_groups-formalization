module

public import QINilpotent.PaperII.SymbolCohomologyAction.Group

/-! Highest-vector spaces and loss comparisons directly on the cohomology quotient. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Cohom
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k q : ℕ}
    {α : Dual ℂ (Vec L)} {ρ : Dual ℂ (Vec V)} {x y : Vec L} {u : Vec V}
    {B : Vec (Chain L (n+1))} {C : Vec (Chain L (n+2))} {Z : Vec (Chain L n)}
variable {X Y : Vec (V →L[ℝ] V)} {r : ℂ}
    {ι : Type*} {K : ChamberC H ι} {μ θ δ : ι → ℝ}
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {R : Cohomology H n q M} {P : Gauge H n}
variable {S : Submodule ℂ (Classes H 0 n q)} {A : V →L[ℝ] V} {l : Dual ℂ (Vec M)}

variable {z : Classes H 0 n q}

noncomputable abbrev axis (K : ChamberC H ι) (n q : ℕ) (j : ι) :=
  act (K.in_alg j) n q

def HasWeight (K : ChamberC H ι) (n q : ℕ) (θ : ι → ℝ) :=
  ∃ z ≠ 0, Eig (axis K n q) θ z

def NoHigher (K : ChamberC H ι) (μ : ι → ℝ) (n q : ℕ) (δ : ι → ℝ) :=
  ∀ ⦃j⦄, q < j → ∀ ⦃θ⦄, δ - (j • μ - θ) ∈ K.cone → ¬ HasWeight K n j θ

noncomputable def highestSpace (K : ChamberC H ι) (S : Submodule ℂ (Classes H 0 n q))
    (θ : ι → ℝ) : Submodule ℂ (Classes H 0 n q) where
  carrier := {z | z ∈ S ∧ Eig (axis K n q) θ z ∧ ∀ X, ∀ h : K.Negative X,
    act (mem_algebra (closed_full H) h.1) n q z = 0}
  zero_mem' := ⟨S.zero_mem,fun _ => by rw [map_zero,smul_zero],fun _ _ => map_zero _⟩
  add_mem' := by
    rintro u v ⟨a,b,c⟩ ⟨d,e,f⟩
    exact ⟨S.add_mem a d,fun t => by rw [map_add,b t,e t,smul_add],
      fun X t => by rw [map_add,c X t,f X t,zero_add]⟩
  smul_mem' := by
    rintro w u ⟨a,b,c⟩
    exact ⟨S.smul_mem w a,fun t => by rw [map_smul,b t,smul_comm],
      fun X t => by rw [map_smul,c X t,smul_zero]⟩

theorem realised_weight (R : Cohomology H n q M) (P : Gauge H n) :
    Eig (axis K n q) θ (realise R P l) ↔ RowEig (K.modl R) θ l := by
  constructor
  · intro h t
    have d := h t
    rw [axis,act_realise,← map_smul] at d
    exact LinearMap.congr_fun ((realise R P).injective d)
  intro h t
  rw [axis,act_realise,← map_smul]
  exact congrArg (realise R P) (LinearMap.ext (h t))

theorem realised_high (R : Cohomology H n q M) (P : Gauge H n) :
    realise R P l ∈ highestSpace K S θ ∧ realise R P l ≠ 0 ↔
      row l ∈ rows R P S ∧ K.High R θ l := by
  rw [mem_rows,map_ne_zero_iff _ (realise R P).injective]
  constructor
  · rintro ⟨⟨a,b,c⟩,d⟩
    refine ⟨a,d,(realised_weight R P).mp b,?_⟩
    intro X h u
    have t := c X h
    rw [act_realise,map_eq_zero_iff _ (realise R P).injective] at t
    exact LinearMap.congr_fun t u
  rintro ⟨a,b⟩
  refine ⟨⟨a,(realised_weight R P).mpr b.wt,?_⟩,b.ne⟩
  intro X h
  rw [act_realise,map_eq_zero_iff _ (realise R P).injective]
  exact LinearMap.ext (b.top X h)

theorem weight_iff (p : PolarGroup (fullGroup H.horizontal)) :
    HasWeight K n q (label q μ δ) ↔ K.Occurs μ n q δ := by
  obtain ⟨M,ng,ip,fd,⟨R⟩⟩ := cohomology p n q
  obtain ⟨P⟩ := projection p (kernel_stable H n)
  rw [cohom_weight_iff R P]
  constructor
  · rintro ⟨z,t,h⟩
    obtain ⟨l,rfl⟩ := (realise R P).surjective z
    exact ⟨_,(map_ne_zero_iff _ (realise R P).injective).mp t,(realised_weight R P).mp h⟩
  rintro ⟨l,t,h⟩
  exact ⟨_,(map_ne_zero_iff _ (realise R P).injective).mpr t,(realised_weight R P).mpr h⟩

theorem noHigher_iff (p : PolarGroup (fullGroup H.horizontal)) :
    NoHigher K μ n q δ ↔ K.NoHigher μ n q δ := by
  constructor
  · intro t j v κ m a
    exact t v (θ := label j μ κ) (by rwa [label,sub_sub_cancel]) ((weight_iff p).mpr a)
  intro t j v σ m a
  apply t v m
  rw [← weight_iff p,label,sub_sub_cancel]
  exact a

end SymbolComplex.Cohom

end QINilpotent.PaperII
