module

public import QINilpotent.PaperII.Diagram.Peel

/-! The negative simple spaces generate the lowering algebra.
Project in a single root space and raise the orthogonal remainder. -/
@[expose] public section
namespace QINilpotent.PaperII.Diagram
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}

theorem generate_root (c : Chamber G D) (closed : BracketClosed M)
    (base : ∀ α ∈ nodes G D, rootSpace G T (-α) ≤ M) (b : β ∈ positive G D) :
    rootSpace G T (-β) ≤ M := by
  apply descent c _ b
  intro γ g ih A m
  obtain ⟨B,h,p⟩ := frob_projection (M ⊓ rootSpace G T (-γ)) A
  by_cases e : A - B = 0
  · rw [sub_eq_zero.mp e]; exact h.1
  obtain ⟨α,a,d⟩ := some_pair c g
  by_cases f : α = γ
  · exact base _ (f ▸ a) m
  obtain ⟨X,x,n⟩ := mem_adjointWeights.mp a.1.2
  have y := (rootSpace G T (-γ)).sub_mem m h.2
  have z := raised c x y
  have k := raise_ne c x y n e d
  obtain ⟨w,l⟩ := smaller c a g f z k
  have r := root_bracket c.closed x z
  rw [neg_sub,← add_sub_assoc,neg_add_cancel,zero_sub] at r
  have s := p _ ⟨closed (base _ a x) (ih _ w l z),r⟩
  apply (k (frob_zero ?_)).elim
  rw [frob_br (X†),ContinuousLinearMap.adjoint_adjoint]
  exact s

theorem generate (c : Chamber G D) (closed : BracketClosed M)
    (base : ∀ α ∈ nodes G D, rootSpace G T (-α) ≤ M) : lowering G D ≤ M := by
  apply iSup_le
  rintro ⟨γ,h⟩ X m
  by_cases n : X = 0
  · rw [n]; exact Submodule.zero_mem _
  have g : -γ ∈ positive G D := ⟨by rwa [LinearMap.neg_apply,← map_neg],
    mem_adjointWeights.mpr ⟨_,by rwa [neg_neg],n⟩⟩
  exact generate_root c closed base g (by rwa [neg_neg])

theorem simple_suffices (c : Chamber G D) (u : Highest G D μ) (a : hSpace T μ ≤ F)
    (base : ∀ α ∈ nodes G D, rootSpace G T (-α) ≤ preserving F) :
    cyclic G (hSpace T μ) ≤ F :=
  lower_suffices c.torus c.closed c.regular u a (generate c
    (fun _ _ x y => (preserving F).sub_mem (preserves_mul x y) (preserves_mul y x)) base)

end QINilpotent.PaperII.Diagram
