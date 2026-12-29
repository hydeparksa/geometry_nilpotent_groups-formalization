module

public import QINilpotent.PaperII.Wall.Gap

/-! Paper II §11, mult:wall. The two obstructions use the same
positive pairing. We only need a nonzero highest vector, and properness
of a commuting face already follows from the nonzero third tensor. -/
@[expose] public section
namespace QINilpotent.PaperII.Wall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit FirstRow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

structure Result (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (μ : T →ₗ[ℝ] ℝ)
    (J : Set (T →ₗ[ℝ] ℝ)) : Prop where
  reached : ∀ x ∈ hSpace T μ, x ≠ 0 → ∀ ξ, Full J ξ → Reached G μ ξ x
  short : ∀ η ∈ positive G D, Full J η → 2 * μ (sharp T η) ≤ η (sharp T η)
  internal : ∀ α ∈ J, α ∈ active G D μ → ∀ β ∈ nodes G D, β ∈ active G D μ → β ∈ J

open NNReal Reduction
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
    {a : V ≃ₗ[ℝ] V} {k l : ℝ≥0}
variable {J I : Set (T →ₗ[ℝ] ℝ)} {γ ξ η : T →ₗ[ℝ] ℝ}

theorem mult_wall (r : Reduced H vol B) (p : Generated (fullGroup H.horizontal) Y μ)
    (u : TopWeight Y μ) (s : Separates Y (hWeights T))
    (j : J ⊆ nodes (fullGroup H.horizontal) Y)
    (t : Path.Commutes e i (piece μ J)) (n : 2 ≤ finrank ℝ (piece μ J))
    (w : Wide (fullGroup H.horizontal) Y μ J) :
    Result (fullGroup H.horizontal) Y μ J := by
  obtain ⟨Z,o⟩ := outside p.toChamber j
  have f {β : T →ₗ[ℝ] ℝ} {x : V} := failure (β := β) (x := x) r p u s j (fun v z => t _ v.property _ z.property) n w o
  have h (x) (m : x ∈ hSpace T μ) (k : x ≠ 0) (ξ) (d : Full J ξ) :
      Reached (fullGroup H.horizontal) μ ξ x := by
    obtain ⟨β,b,v,t⟩ := touches p (t.proper r.third)
    obtain ⟨γ,X,a⟩ := f b v t m k
    exact (witness p j o b v m a).reached p j m d
  obtain ⟨x,m,k⟩ := mem_weights.mp p.highest.occurs
  refine ⟨h,?_,?_⟩
  · intro η a b
    by_contra! e
    have q := ne_of_positive a
    have v : 1 < μ (coroot η) := by
      apply lt_of_mul_lt_mul_right _ (factor_pos q).le
      rw [one_mul,← Edge.evaluate q]
      unfold factor
      linarith
    exact second p a v m k (h x m k _ (b.add b.mem))
  intro α a i β b c
  by_contra v
  obtain ⟨γ,X,z⟩ := f b v (active_touches p c J) m k
  have l := witness p j o b v m z
  exact l.mixed p j m k a i (activity p j o b v c z l.positive)

theorem one (r : Reduced H vol B) (p : Generated (fullGroup H.horizontal) Y μ)
    (u : TopWeight Y μ) (s : Separates Y (hWeights T))
    (a : α ∈ nodes (fullGroup H.horizontal) Y)
    (b : α ∈ active (fullGroup H.horizontal) Y μ)
    (t : Path.Commutes e i (piece μ {α})) : μ (coroot α) = 1 := by
  have h := (p.active_iff a.1).mp b
  apply le_antisymm
  · by_contra! q
    have f := mult_wall r p u s (singleton_subset_iff.mpr a) t
      (dimension p b (mem_singleton α)) (wide p a q)
    have v := f.short _ a.1 (.single α)
    have n := ne_of_positive a.1
    rw [Edge.evaluate n μ,Edge.evaluate n α,coroot_value n] at v
    nlinarith [mul_pos (sub_pos.mpr q) (factor_pos n)]
  obtain ⟨d,e⟩ := p.mark a.1
  rw [e] at h ⊢
  exact_mod_cast (show 1 ≤ d from Nat.one_le_of_lt (by exact_mod_cast h))

end QINilpotent.PaperII.Wall
