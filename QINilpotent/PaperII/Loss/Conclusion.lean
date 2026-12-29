module

public import QINilpotent.PaperII.Loss.Highest
public import QINilpotent.PaperII.Span.Conclusion

/-! The full group acts on the single compact orbit of the highest space.
In the geometric setting the spanning assertion is a theorem of §5. -/
@[expose] public section
namespace QINilpotent.PaperII.Loss
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
    {W : Type*} [AddCommGroup W] [Module ℝ W] {j l z : W} {π : (T →ₗ[ℝ] ℝ) →ₗ[ℝ] W}
variable {d : System G T W}

theorem unique_top (p : Generated G D μ) (k : F ∈ tops G D (hSpace T μ)) :
    F = hSpace T μ := by
  by_contra n
  have b := summand_orthogonal p.torus p.closed p.polar p.regular p.highest k
    (mem_tops G D (hSpace T μ)) n
  rw [p.spans,Submodule.top_orthogonal_eq_bot] at b
  obtain ⟨ν,h,rfl⟩ := translated_weight p.highest k
  exact h.occurs (bot_unique ((le_cyclic G _).trans b))

theorem highest_orbit (p : Generated G D μ) :
    (fun A => push A (hSpace T μ)) '' operators G = orbit (K G) (hSpace T μ) := by
  rw [← orbit_eq p.torus p.closed p.polar p.regular p.highest]
  refine Subset.antisymm ?_ (image_mono (principal_sub _))
  rintro _ ⟨A,a,rfl⟩
  obtain ⟨B,b,C,c,rfl⟩ := p.torus.factors p.closed p.polar p.regular a
  exact ⟨B,b,by dsimp only; rw [push_mul,unique_top p (show push C (hSpace T μ) ∈ tops G D _
    from ⟨C,c,rfl⟩)]⟩

end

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

theorem generated (p : PolarGroup (fullGroup H.horizontal)) (zero : H.tensor.first = ⊥)
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0) (n : Normalised H.horizontal vol B)
    (irr : irreducibleBlocks H.horizontal vol B)
    (t : Torus (fullGroup H.horizontal) T) (reg : Regular (fullGroup H.horizontal) Y)
    (sep : Separates Y (hWeights T)) (u : TopWeight Y μ) :
    Generated (fullGroup H.horizontal) Y μ :=
  ⟨⟨t,closed_full H,p,reg⟩,u.highest _,red_span p zero nz n irr t reg sep u⟩

end QINilpotent.PaperII.Loss
