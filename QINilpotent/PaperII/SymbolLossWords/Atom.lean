module

public import QINilpotent.PaperII.SymbolLossIdeal.Lowering

/-! Homogeneous right-nested words span each exterior degree. Losses of the letters are always nonnegative simple-root combinations. -/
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
    {b₁ : V ≃ₗ[ℝ] V} {A₁ : L →L[ℝ] L}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {C₁ : Chain L 1} {C₃ : Chain L 3}
    {ξ : L →L[ℝ] ℝ}
variable (g : Generated (fullGroup H.horizontal) Y μ)

abbrev RootWord (H : Stratified e D i c) (Y : T) (μ : T →ₗ[ℝ] ℝ) :=
  Word (fullGroup H.horizontal) μ (nodes (fullGroup H.horizontal) Y)

/-- An atom of index j has degree j+1. -/
inductive Atom (H : Stratified e D i c) (Y : T) (μ : T →ₗ[ℝ] ℝ) :
    ℕ → (T →ₗ[ℝ] ℝ) → L → Prop
  | start {ν : T →ₗ[ℝ] ℝ} {v : V} : RootWord H Y μ ν v → Atom H Y μ 0 (μ-ν) (i v)
  | next {ν : T →ₗ[ℝ] ℝ} {v : V} {j : ℕ} {δ : T →ₗ[ℝ] ℝ} {x : L} : RootWord H Y μ ν v → Atom H Y μ j δ x →
      Atom H Y μ (j+1) ((μ-ν)+δ) (e.ad (i v) x)

def atoms (H : Stratified e D i c) (Y : T) (μ : T →ₗ[ℝ] ℝ) :=
  {x : L | ∃ j δ, Atom H Y μ j δ x}

theorem Atom.loss (b : Atom H Y μ j δ x) : δ ∈ cone H Y := by
  induction b with
  | start h => exact Word.loss h
  | next h _ t => exact (cone H Y).add_mem (Word.loss h) t

include g

theorem Atom.letter (b : Atom H Y μ j δ x) : Letter H μ j δ x := by
  induction b with
  | start h => exact letter_of_weight g h.weight
  | next h _ t => simpa only [zero_add] using (letter_of_weight g h.weight).ad g t

theorem atoms_span : Submodule.span ℝ (atoms H Y μ) = ⊤ := by
  let S := Submodule.span ℝ (atoms H Y μ)
  refine H.eq_top ?_ ?_
  · intro v
    suffices Submodule.span ℝ (vectors (fullGroup H.horizontal) μ (nodes _ Y)) ≤
        S.comap i by rw [g.words] at this; exact this Submodule.mem_top
    refine Submodule.span_le.mpr ?_
    rintro u ⟨_,m⟩
    exact Submodule.subset_span ⟨_,_,Atom.start m⟩
  intro v x hx
  let f := (e.ad.flip x).toLinearMap.comp i
  suffices Submodule.span ℝ (vectors (fullGroup H.horizontal) μ (nodes _ Y)) ≤
      S.comap f by rw [g.words] at this; exact this Submodule.mem_top
  refine Submodule.span_le.mpr ?_
  rintro u ⟨ν,m⟩
  suffices S ≤ S.comap (e.ad (i u)).toLinearMap from this hx
  refine Submodule.span_le.mpr ?_
  rintro y ⟨j,δ,n⟩
  exact Submodule.subset_span ⟨_,_,Atom.next m n⟩

theorem split_loss (a : δ ∈ cone H Y) (b : κ ∈ cone H Y)
    (s : δ + κ = 0 ∨ δ + κ ∈ nodes (fullGroup H.horizontal) Y) : δ = 0 ∨ κ = 0 := by
  obtain ⟨Z,t⟩ := prescribe g.toChamber fun _ => 1
  have p {α : T →ₗ[ℝ] ℝ} (m : α ∈ cone H Y) : α = 0 ∨ 1 ≤ α Z := by
    induction m using AddSubmonoid.closure_induction with
    | zero => exact Or.inl rfl
    | mem α h => exact Or.inr (t _ h).ge
    | add α β _ _ a b =>
      rcases a with rfl|a
      · rw [zero_add]; exact b
      rcases b with rfl|b
      · rw [add_zero]; exact Or.inr a
      right
      rw [LinearMap.add_apply]
      linarith
  by_contra! h
  have l := (p a).resolve_left h.1
  have m := (p b).resolve_left h.2
  have u : (δ + κ) Z ≤ 1 := by
    rcases s with s|s
    · rw [s,LinearMap.zero_apply]; exact zero_le_one
    exact (t _ s).le
  rw [LinearMap.add_apply] at u
  linarith

end SymbolLoss

end QINilpotent.PaperII
