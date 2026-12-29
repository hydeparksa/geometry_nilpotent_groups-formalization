module

public import QINilpotent.PaperII.Envelope.Words

/-! From identities on a component of the wall stabiliser to
identities for all words in its infinitesimal rotations. -/
@[expose] public section
namespace QINilpotent.PaperII.Envelope
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit Wall

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {E F : Submodule ℝ V} {P R Z : V →L[ℝ] V}
    {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : (V →L[ℝ] V) →ₗ[ℝ] L} {n : ℕ} {u v w : List (V →L[ℝ] V)}

theorem closed (g : ClosedGroup G) (E : Submodule ℝ V) : ClosedGroup (Face.stabiliser G E) := by
  intro A h _
  rwa [(Face.compact_stabiliser g E).isClosed.closure_eq] at h

theorem member : A ∈ operators (Face.stabiliser G E) ↔ A ∈ operators (K G) ∧ A ∈ preserving E := by
  constructor
  · rintro ⟨a,h,rfl⟩
    exact ⟨⟨a,h.1,rfl⟩,h.2⟩
  rintro ⟨⟨a,h,rfl⟩,p⟩
  exact ⟨a,⟨h,p⟩,rfl⟩

theorem skew_mem (g : ClosedGroup G) (a : X ∈ alg G) (s : X† = -X) (p : X ∈ preserving E) :
    X ∈ alg (Face.stabiliser G E) :=
  mem_alg (fun t => member.mpr ⟨g.skew_line a s t,preserves_flow p t⟩)

def Vanishes (G : Subgroup (V ≃ₗ[ℝ] V)) (E : Submodule ℝ V) (P : V →L[ℝ] V)
    (φ : (V →L[ℝ] V) →ₗ[ℝ] L) :=
  ∀ A ∈ MatrixGroup.principal (Face.stabiliser G E), φ (A*P) = 0

theorem Vanishes.move (h : Vanishes G E P φ) (k : A ∈ MatrixGroup.principal (Face.stabiliser G E)) :
    Vanishes G E (A*P) φ := by
  intro B b
  rw [← mul_assoc]
  exact h _ (principal_mul b k)

theorem Vanishes.deriv (h : Vanishes G E P φ) (g : ClosedGroup G)
    (a : X ∈ alg G) (s : X† = -X) (p : X ∈ preserving E) : Vanishes G E (X*P) φ := by
  intro B b
  rw [← mul_assoc]
  have v := ((flow_deriv_zero X).const_mul B).mul_const P
  change B * X * P ∈ φ.ker
  apply deriv_mem v
  exact Eventually.of_forall fun t => h _ (principal_mul b
    ((closed g E).line_principal (skew_mem g a s p) t))

theorem Vanishes.rules (h : Vanishes G E P φ) (g : ClosedGroup G)
    (u : ∀ X ∈ alg G, ∀ B, φ B = 0 → φ (X*B + B*X†) = 0) : Rules G E P φ := by
  refine ⟨g,?_,u⟩
  intro w t
  suffices b : Vanishes G E (w.prod * P) φ by simpa using b _ (principal_one _)
  induction w with
  | nil => simpa
  | cons X w ih =>
    obtain ⟨a,s⟩ := t X List.mem_cons_self
    rw [List.prod_cons,mul_assoc]
    exact (ih (fun _ m => t _ (List.mem_cons_of_mem _ m))).deriv g a.mem s a.row

end QINilpotent.PaperII.Envelope
