module

public import QINilpotent.PaperII.Propagation.Selection
public import QINilpotent.PaperII.Wall.Support

/-! The path sum has full support in the sense required
by the obstruction for a commuting face. -/
@[expose] public section
namespace QINilpotent.PaperII.Propagation
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Edge QINilpotent.PaperII.Path
open NormedSpace


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

theorem full (p : Route G D α J η) : Wall.Full J η := by
  induction p with
  | last => exact .single _
  | @prepend β δ ξ I t b w f s j ih =>
    have m : β ∈ AddSubmonoid.closure (insert β I) :=
      AddSubmonoid.subset_closure (mem_insert _ _)
    have k := AddSubmonoid.closure_mono (subset_insert β I)
    refine ⟨add_mem m (k ih.mem),?_⟩
    intro γ h
    rcases h with rfl|a
    · exact ⟨ξ,k ih.mem,rfl⟩
    obtain ⟨ν,l,e⟩ := ih.contains γ a
    exact ⟨β+ν,add_mem m (k l),by rw [e,add_left_comm]⟩

end QINilpotent.PaperII.Propagation
