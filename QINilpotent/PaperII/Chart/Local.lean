module

public import QINilpotent.PaperII.Chart.Stabiliser

/-! A linear complement to the stabiliser suffices locally.
The compact directions then suffice on the entire connected orbit. -/
@[expose] public section
namespace QINilpotent.PaperII.Chart
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic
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

theorem local_orbit (hg : ClosedGroup G) (s : P ⊔ stabiliser G E = alg G) :
    ∀ᶠ A in 𝓝 1, A ∈ operators G → ∃ X ∈ P, push A E = push (exp X) E := by
  have v : P ⊔ stabiliser G E ⊔ stabiliser G E = alg G := by rw [sup_assoc,sup_idem,s]
  filter_upwards [local_three hg v] with A h
  intro a
  obtain ⟨X,x,Y,y,Z,z,rfl⟩ := h a
  exact ⟨X,x,by rw [push_mul,push_eq (hg.exp_mem z.1) (preserves_exp z.2),
    push_mul,push_eq (hg.exp_mem y.1) (preserves_exp y.2)]⟩

theorem compact (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (f : Exposes H r S) : orbit G (faceSpace S) = orbit (K G) (faceSpace S) := by
  let E := faceSpace S
  have k : principal G ⊆ saturation G (preserving E) := by
    refine saturate hg (preserving E).isClosed_of_finiteDimensional
      (fun _ _ _ _ => preserves_mul) ?_
    filter_upwards [local_orbit hg (compact_sum t hg p f)] with A h
    intro a
    obtain ⟨X,x,e⟩ := h a
    have m := hg.closed_K.exp_principal x
    refine ⟨_,m,push_le.mp ?_⟩
    rw [push_mul,e,← push_mul,(mem_K.mp (principal_sub _ m)).2,push_one]
  refine Subset.antisymm ?_ (image_mono (principal_mono (K_le G)))
  rintro _ ⟨A,a,rfl⟩
  obtain ⟨B,b,m⟩ := k a
  have z := principal_sub _ b
  have e := push_eq (operators_mul (mem_K.mp (adj_K z)).1 (principal_sub _ a)) m
  have d := congrArg (push B) e
  rw [← push_mul,← mul_assoc,K_mul_adj z,one_mul] at d
  exact ⟨B,b,d.symm⟩

end QINilpotent.PaperII.Chart
