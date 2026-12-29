module

public import QINilpotent.PaperII.Parabolic.Directions

/-! Record the weight at the end of each simple lowering
word. A word with loss in ℕJ uses only letters in J. -/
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

structure Generated (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (μ : T →ₗ[ℝ] ℝ) : Prop
    extends Chamber G D where
  highest : Highest G D μ
  spans : cyclic G (hSpace T μ) = ⊤

inductive Word (G : Subgroup (V ≃ₗ[ℝ] V)) (μ : T →ₗ[ℝ] ℝ) (J : Set (T →ₗ[ℝ] ℝ)) :
    (T →ₗ[ℝ] ℝ) → V → Prop
  | start {x : V} : x ∈ hSpace T μ → Word G μ J μ x
  | lower {ν : T →ₗ[ℝ] ℝ} {x : V} {α : T →ₗ[ℝ] ℝ} {X : V →L[ℝ] V} : Word G μ J ν x → α ∈ J → X ∈ rootSpace G T (-α) →
      Word G μ J (ν-α) (X x)

theorem Word.weight (w : Word G μ J ν x) : x ∈ hSpace T ν := by
  induction w with
  | start m => exact m
  | lower _ _ b ih => rw [sub_eq_add_neg]; exact root_shift b ih

theorem Word.loss (w : Word G μ J ν x) : μ - ν ∈ AddSubmonoid.closure J := by
  induction w with
  | start => rw [sub_self]; exact zero_mem _
  | lower _ a _ ih => rw [← sub_add]; exact add_mem ih (AddSubmonoid.subset_closure a)

theorem Word.nonneg (w : Word G μ J ν x) (q : ∀ α ∈ J, 0 ≤ α H) : ν H ≤ μ H := by
  induction w with
  | start => exact le_rfl
  | lower _ a _ ih => rw [LinearMap.sub_apply]; exact (sub_le_self _ (q _ a)).trans ih

theorem Word.restrict (w : Word G μ (nodes G D) ν x) (d : Outside G D J H) (h : ν H = μ H) :
    Word G μ J ν x := by
  induction w with
  | start m => exact .start m
  | @lower ν x α X w a b ih =>
    rw [LinearMap.sub_apply] at h
    have q := w.nonneg (fun _ m => d.nonneg m)
    have m : α ∈ J := by
      by_contra n
      rw [d.unit _ a n] at h
      linarith
    rw [d.vanish _ m,sub_zero] at h
    exact .lower (ih h) m b

def vectors (G : Subgroup (V ≃ₗ[ℝ] V)) (μ : T →ₗ[ℝ] ℝ) (J : Set (T →ₗ[ℝ] ℝ)) :=
  {x : V | ∃ ν, Word G μ J ν x}

theorem Generated.words (g : Generated G D μ) :
    Submodule.span ℝ (vectors G μ (nodes G D)) = ⊤ := by
  apply top_unique
  rw [← g.spans]
  refine simple_suffices g.toChamber g.highest
    (fun x m => Submodule.subset_span ⟨μ,.start m⟩) ?_
  intro α a X b x h
  induction h using Submodule.span_induction with
  | mem y m =>
    obtain ⟨ν,w⟩ := m
    exact Submodule.subset_span ⟨_,w.lower a b⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end QINilpotent.PaperII.Parabolic
