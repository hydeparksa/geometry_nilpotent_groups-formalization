module

public import QINilpotent.PaperII.WallLine.Axis

/-! On the wall every element of the identity component is
a real polynomial in the same skew operator. This linear condition
passes from powers to the exponential series. -/
@[expose] public section
namespace QINilpotent.PaperII.WallLine
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit Wall Envelope

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

noncomputable def polynomials (X : V →L[ℝ] V) :=
  Submodule.span ℝ (Set.range fun n : ℕ => X^n)

omit [FiniteDimensional ℝ V] in
theorem next_power (b : B ∈ polynomials X) : B*X ∈ polynomials X := by
  refine Submodule.span_induction (p := fun A _ => A*X ∈ polynomials X) ?_
    (by rw [zero_mul]; exact Submodule.zero_mem _) ?_ ?_ b
  · rintro _ ⟨n,rfl⟩
    rw [← pow_succ]
    exact Submodule.subset_span ⟨n+1,rfl⟩
  · intro Y Z _ _ h k
    rw [add_mul]
    exact Submodule.add_mem _ h k
  intro r Y _ h
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ h

omit [FiniteDimensional ℝ V] in
theorem scalar_next_power (b : B ∈ polynomials X) (r : ℝ) :
    B * (r • X) ∈ polynomials X := by
  rw [mul_smul_comm]
  exact Submodule.smul_mem _ _ (next_power b)

theorem reverse_polynomial (a : X† * A = A * X) (b : B ∈ polynomials X) :
    B† * A = A * B := by
  refine Submodule.span_induction (p := fun C _ => C† * A = A * C) ?_
    (by rw [map_zero,zero_mul,mul_zero]) ?_ ?_ b
  · rintro _ ⟨n,rfl⟩
    rw [show (X^n)† = (X†)^n from star_pow X n]
    exact (show SemiconjBy A X (X†) from a.symm).pow_right n |>.symm
  · intro Y Z _ _ h k
    rw [map_add,add_mul,h,k,mul_add]
  intro r Y _ h
  rw [adj_smul,smul_mul_assoc,h,mul_smul_comm]

theorem Thin.polynomial (d : Thin G D μ α X)
    (b : B ∈ MatrixGroup.principal (Face.stabiliser G (piece μ {α}))) :
    let E := piece μ {α}
    compress E E B ∈ polynomials (compress E E (X-X†)) := by
  intro E
  let P := (polynomials (compress E E (X-X†))).comap (compress E E)
  refine (Envelope.closed d.closed _).generate (P := fun A => A ∈ P) ?_ ?_ b
  · change compress E E 1 ∈ polynomials _
    rw [compress_one]
    exact Submodule.subset_span ⟨0,pow_zero _⟩
  intro A _ h Z z t
  apply right_flow_mem h _ t
  obtain ⟨p,r,e⟩ := d.axis z
  intro C c
  change compress E E (C*Z) ∈ polynomials _
  rw [compress_mul C p,e]
  exact scalar_next_power c r

end QINilpotent.PaperII.WallLine
