module

public import QINilpotent.PaperII.Parabolic.Words

/-! Project the spanning words to one weight at a time.
This also gives the non-negative integral loss of every weight. -/
@[expose] public section
namespace QINilpotent.PaperII.Parabolic
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}

theorem Generated.at_weight (g : Generated G D μ) (ν : T →ₗ[ℝ] ℝ) :
    hSpace T ν ≤ Submodule.span ℝ {x | Word G μ (nodes G D) ν x} := by
  let P := (hSpace T ν).starProjection
  have t : Submodule.span ℝ (vectors G μ (nodes G D)) ≤
      (Submodule.span ℝ {x | Word G μ (nodes G D) ν x}).comap P.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨β,w⟩
    change (hSpace T ν).starProjection x ∈ Submodule.span ℝ {x | Word G μ (nodes G D) ν x}
    by_cases h : ν = β
    · subst β
      rw [Submodule.starProjection_eq_self_iff.mpr w.weight]
      exact Submodule.subset_span w
    have e : x ∈ (hSpace T ν)ᗮ := fun _ m => g.torus.orthogonal h m w.weight
    rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr e]
    exact Submodule.zero_mem _
  rw [g.words] at t
  intro x m
  have p := t (show x ∈ (⊤ : Submodule ℝ V) from trivial)
  change (hSpace T ν).starProjection x ∈ Submodule.span ℝ {x | Word G μ (nodes G D) ν x} at p
  rwa [Submodule.starProjection_eq_self_iff.mpr m] at p

theorem Generated.word (g : Generated G D μ) (b : ν ∈ hWeights T) :
    ∃ x, Word G μ (nodes G D) ν x ∧ x ≠ 0 := by
  by_contra! h
  apply b
  refine bot_unique ((g.at_weight ν).trans (Submodule.span_le.mpr ?_))
  intro x w
  rw [h x w]
  exact Submodule.zero_mem _

theorem Generated.loss (g : Generated G D μ) (b : ν ∈ hWeights T) :
    μ - ν ∈ AddSubmonoid.closure (nodes G D) := by
  obtain ⟨_,w,_⟩ := g.word b
  exact w.loss

def weights (μ : T →ₗ[ℝ] ℝ) (J : Set (T →ₗ[ℝ] ℝ)) :=
  {ν ∈ hWeights T | μ - ν ∈ AddSubmonoid.closure J}

noncomputable def piece (μ : T →ₗ[ℝ] ℝ) (J : Set (T →ₗ[ℝ] ℝ)) : Submodule ℝ V :=
  faceSpace (weights μ J)

theorem Generated.exposes (g : Generated G D μ) (d : Outside G D J H) :
    Exposes H (μ H) (weights μ J) where
  subset := fun _ a => a.1
  bound := fun _ m => sub_nonneg.mp (d.exact (g.loss m)).1
  on_face := fun _ m => ⟨fun h => (sub_eq_zero.mp (loss_vanish d.vanish h.2)).symm,
    fun h => ⟨m,(d.exact (g.loss m)).2 (by rw [LinearMap.sub_apply,h,sub_self])⟩⟩

end QINilpotent.PaperII.Parabolic
