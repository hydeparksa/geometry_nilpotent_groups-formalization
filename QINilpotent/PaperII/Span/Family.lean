module

public import QINilpotent.PaperII.Span.Bounds

/-! Index the summands in Lemma red:orbit by the highest
weights of the translated generating spaces. -/
@[expose] public section
namespace QINilpotent.PaperII.Span
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Retract
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F W : Submodule ℝ V} {H Z : T} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}

structure Family (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (μ : T →ₗ[ℝ] ℝ)
    (S : Set (T →ₗ[ℝ] ℝ)) : Prop extends Chamber G D where
  irr : Adapted.Irreducible G
  top : TopWeight D μ
  sep : Separates D (hWeights T)
  noncompact : derived (alg G) ⊓ symmetric V ≠ ⊥
  members : ∀ ν, ν ∈ S ↔ Highest G D ν ∧ hSpace T ν ∈ tops G D (hSpace T μ)

theorem Family.first (f : Family G D μ S) : μ ∈ S :=
  (f.members μ).mpr ⟨f.top.highest _,mem_tops _ _ _⟩

theorem Family.highest (f : Family G D μ S) (m : ν ∈ S) : Highest G D ν :=
  ((f.members _).mp m).1

theorem Family.occurs (f : Family G D μ S) : S ⊆ hWeights T :=
  fun _ m => (f.highest m).occurs

theorem Family.finite (f : Family G D μ S) : S.Finite := f.torus.finite_horizontal.subset f.occurs

theorem Family.wins (f : Family G D μ S) (m : ν ∈ S) (n : ν ≠ μ) : ν D < μ D :=
  (f.top.top _ (f.occurs m)).lt_of_ne fun e => n (f.sep (f.occurs m) f.top.occurs e)

theorem Family.index (f : Family G D μ S) (m : ν ∈ S) :
    hSpace T ν ∈ tops G D (hSpace T μ) := ((f.members _).mp m).2

theorem Family.recognise (f : Family G D μ S) (m : E ∈ tops G D (hSpace T μ)) :
    ∃ ν ∈ S, E = hSpace T ν := by
  obtain ⟨ν,h,rfl⟩ := translated_weight (f.top.highest _) m
  exact ⟨ν,(f.members _).mpr ⟨h,m⟩,rfl⟩

theorem Family.spans (f : Family G D μ S) (h : ∀ ν ∈ S, cyclic G (hSpace T ν) ≤ E) : E = ⊤ := by
  apply top_unique
  rw [← summand_span f.torus f.closed f.polar f.regular f.irr (f.top.highest G)]
  apply iSup₂_le
  intro F m
  obtain ⟨ν,u,rfl⟩ := f.recognise m
  exact h ν u

theorem Family.others (f : Family G D μ S) (p : cyclic G (hSpace T μ) ≠ ⊤) :
    ∃ ν ∈ S, ν ≠ μ := by
  by_contra! h
  exact p (f.spans fun ν m => (h ν m).symm ▸ le_rfl)

theorem Family.orthogonal (f : Family G D μ S) (a : α ∈ S) (b : β ∈ S) (n : α ≠ β) :
    cyclic G (hSpace T α) ≤ (cyclic G (hSpace T β))ᗮ :=
  cyclic_orthogonal f.torus f.closed f.polar f.regular (f.highest a) (f.highest b) n

theorem Family.transitive (f : Family G D μ S) (a : α ∈ S) (b : β ∈ S) :
    ∃ A ∈ operators (Mstar G D), push A (hSpace T α) = hSpace T β :=
  top_transitive (f.index a) (f.index b)

theorem Family.dimension (f : Family G D μ S) (a : α ∈ S) :
    finrank ℝ (hSpace T α) = finrank ℝ (hSpace T μ) := by
  obtain ⟨A,m,g⟩ := f.transitive f.first a
  rw [← g,push_finrank m]

end QINilpotent.PaperII.Span
