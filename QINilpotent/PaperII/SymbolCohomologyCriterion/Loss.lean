module

public import QINilpotent.PaperII.SymbolCohomologyCriterion.Theorem
public import QINilpotent.PaperII.SymbolComplexCoordinates.Cone

/-! All cohomology losses are nonnegative integral combinations of simple roots. -/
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

def generated (K : ChamberC H ι) (μ : ι → ℝ) (n : ℕ) :=
  {C : Vec (Chain L n) | ∃ q δ, PureC K μ q δ C ∧ δ ∈ K.gaps μ}

theorem generated_span (K : ChamberC H ι) (μ : ι → ℝ) (n : ℕ) :
    Submodule.span ℂ (generated K μ n) = ⊤ := by
  induction n with
  | zero =>
    exact chains_top (fun v => Submodule.subset_span ⟨_,_,pureC_zero K μ v,zero_mem _⟩)
  | succ n ih =>
    let S := Submodule.span ℂ (generated K μ (n+1))
    apply ins_top
    intro x C
    suffices (⊤ : Submodule ℂ (Vec L)) ≤ S.comap ((ins n).flip C) from this Submodule.mem_top
    rw [← lettersC_span K μ]
    apply Submodule.span_le.mpr
    rintro u ⟨_,_,a⟩
    suffices (⊤ : Submodule ℂ (Vec (Chain L n))) ≤ S.comap (ins n u) from this Submodule.mem_top
    rw [← ih]
    apply Submodule.span_le.mpr
    rintro B ⟨_,_,b,t⟩
    exact Submodule.subset_span ⟨_,_,b.ins a,(K.gaps μ).add_mem a.gap t⟩

theorem pure_loss (a : PureC K μ q δ Z) (t : Z ≠ 0) : δ ∈ K.gaps μ := by
  by_contra v
  have b : (⊤ : Submodule ℂ (Vec (Chain L n))) ≤ (piece K μ n q δ).ker := by
    rw [← generated_span K μ n]
    apply Submodule.span_le.mpr
    rintro f ⟨k,θ,m,d⟩
    exact piece_off m (fun u => v ((Prod.mk.inj u).2 ▸ d))
  exact t ((piece_on a).symm.trans (LinearMap.mem_ker.mp (b Submodule.mem_top)))

theorem HasWeight.loss (t : HasWeight K n q θ) (p : PolarGroup (fullGroup H.horizontal))
    (a : Absolute H) (h : K.Highest μ ρ) : q • μ - θ ∈ K.cone := by
  have u : HasWeight K n q (label q μ (q • μ - θ)) := by rwa [label,sub_sub_cancel]
  obtain ⟨B,d,_,v⟩ := (weight_iff p).mp u
  exact h.gaps_le a (pure_loss d (fun e => v (e ▸ Submodule.zero_mem _)))

theorem HasWeight.coordinates (t : HasWeight K n q θ) (p : PolarGroup (fullGroup H.horizontal))
    (a : Absolute H) (h : K.Highest μ ρ) :
    ∃ b : K.Node → ℕ, (∑ i, b i • i.val) = q • μ - θ :=
  ChamberC.cone_iff.mp (t.loss p a h)

theorem HasWeight.unique_coordinates (t : HasWeight K n q θ)
    (p : PolarGroup (fullGroup H.horizontal)) (her : K.Hermitian)
    (a : Absolute H) (h : K.Highest μ ρ) :
    ∃! c : K.Node → ℕ, (∑ i, c i • i.val) = q • μ - θ := by
  obtain ⟨r,v⟩ := t.coordinates p a h
  exact ⟨r,v,fun _ n => ChamberC.combine_injective p her (n.trans v.symm)⟩

end SymbolComplex.Cohom

end QINilpotent.PaperII
