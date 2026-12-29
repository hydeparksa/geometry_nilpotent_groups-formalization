module

public import QINilpotent.PaperII.SymbolPresentationWords.Simple

/-! A simple relation forces the end of the corresponding string of possible generators. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {j k r q : ℕ}
    {u v : V}
    {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H 1 q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {χ ψ : T →ₗ[ℝ] ℝ}
variable {Γ : ChamberC H (Axes (fullGroup H.horizontal) T U)}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {F A' Z W : V →L[ℝ] V}
variable {η : Axes (fullGroup H.horizontal) T U → ℝ}
variable {u₁ v₁ : Vec M} {l : Dual ℂ (Vec M)}
open Stratified
variable {f g z : Free (Vec V)} {P₁ : Gauge H 1} {B₂ : Vec (Chain L 2)} {C₃ : Vec (Chain L 3)}
variable {x y : Vec V} {s : ℂ}


/-- The required words have one lowering and `k` occurrences of the top generator. -/
def Required (K : ChamberC H ι) (μ : ι → ℝ) (x : Vec V) (k : ℕ)
    (S : Submodule ℂ (Free (Vec V))) :=
  ∀ δ, K.Simple δ → K.Mark μ δ → ∀ Z, K.At (-δ) Z → adjointWord H x k Z ∈ S

/-- No relations through degree `k`. -/
def Full (H : Stratified e D i c) (k : ℕ) :=
  ∀ j ≤ k, source H j = ⊥

omit [FiniteDimensional ℝ L] in
theorem full_one (H : Stratified e D i c) : Full H 1 := by
  intro j u
  rcases Nat.eq_zero_or_pos j with rfl|v
  · rw [source,part_zero,inf_bot_eq]
  have z : j = 1 := by omega
  subst j
  apply eq_bot_iff.mpr
  intro f h
  have e := degree_one H h.2
  rw [mem_ideal.mp h.1,map_zero,map_zero] at e
  exact (Submodule.mem_bot ℂ).mpr e.symm

theorem HasWeight.greater (t : HasWeight K q θ) (b : Full H k) : k < q := by
  by_contra! p
  obtain ⟨r,n,_⟩ := t
  obtain ⟨z,rfl⟩ := (smaller H q).mkQ_surjective r
  have e : z = 0 := Subtype.ext ((Submodule.mem_bot ℂ).mp (b _ p ▸ z.property))
  exact n (by rw [e,map_zero])

theorem adjoint_more (v : adjointWord H x k X' ∈ ideal H) (r : k < j) :
    adjointWord H x j X' ∈ brackets H := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [adjoint_succ]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ r) with e|e
    · exact bracket_mem (e ▸ v) _
    exact (brackets H).lie_mem (ih e)

variable (p : PolarGroup (fullGroup H.horizontal)) (b : K.Hermitian)
    (a : Absolute H) (h : K.Highest μ ρ) (w : Eig K.hor μ x) (n : x ≠ 0)

include p b in
theorem Required.contains {S : Submodule ℂ (Free (Vec V))} (v : Required K μ x k S)
    (s : K.Simple δ) (m : K.Mark μ δ) :
    Submodule.span ℂ {f | Formula K μ x (k+1) δ f} ≤ S := by
  apply Submodule.span_le.mpr
  intro f u
  obtain ⟨Z,t,rfl⟩ := Formula.simple p b u s
  exact v _ s m Z t

include p b a h w n in
theorem HasWeight.bound (t : HasWeight K q θ) (v : Required K μ x k (ideal H).toSubmodule)
    (s : K.Simple (q • μ - θ)) (m : K.Mark μ (q • μ - θ)) : q ≤ k+1 := by
  by_contra! u
  obtain ⟨f,y,z⟩ := word_witness a h w n t
  obtain ⟨Z,l,rfl⟩ := y.simple p b s
  exact z (adjoint_more (v _ s m Z l) (by omega))

end SymbolComplex.Presentation

end QINilpotent.PaperII
