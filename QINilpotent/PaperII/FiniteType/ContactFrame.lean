module

public import QINilpotent.PaperII.FiniteType.ContactVariables

/-! Paper II §2, red:minimal. Coordinates in the horizontal space and
the two dual spaces. Using all test covectors in the rows keeps the
triple tensor independent of a choice of matrices. -/
@[expose] public section
namespace QINilpotent.PaperII.FiniteType
open Module

variable {ι κ σ V Z M : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] [AddCommGroup M] [Module ℝ M]

structure Frame (ι κ σ V Z : Type*) [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] where
  v : Basis ι ℝ V
  u : Basis κ ℝ (Dual ℝ V)
  z : Basis σ ℝ (Dual ℝ Z)

namespace Frame

abbrev Index (ι κ σ : Type*) := κ ⊕ (ι × σ) ⊕ σ

def degree : Index ι κ σ → ℕ
  | .inl _ => 2
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

variable (b : Frame ι κ σ V Z)

noncomputable def read (F : Components V Z M) : Index ι κ σ → M
  | .inl i => F.u (b.u i)
  | .inr (.inl (i,j)) => F.w (b.v i) (b.z j)
  | .inr (.inr j) => F.z (b.z j)

noncomputable def make (f : Index ι κ σ → M) : Components V Z M where
  u := b.u.constr ℝ (fun i => f (.inl i))
  w := b.v.constr ℝ (fun i => b.z.constr ℝ (fun j => f (.inr (.inl (i,j)))))
  z := b.z.constr ℝ (fun j => f (.inr (.inr j)))

theorem read_make (f : Index ι κ σ → M) : b.read (b.make f) = f := by
  funext k
  rcases k with i|⟨i,j⟩|j <;> simp only [read,make,Basis.constr_basis]

abbrev Rows (ι κ σ : Type*) := Row ι (Index ι κ σ)

noncomputable def unknowns : Components V Z (Rows ι κ σ) :=
  b.make (term [])

noncomputable def D : V →ₗ[ℝ] End ℂ (Rows ι κ σ) := b.v.constr ℝ prepend

noncomputable def second (R : Triple V Z) (a v : V) (l : Dual ℝ Z) : Rows ι κ σ :=
  b.D v (b.unknowns.w a l) + b.unknowns.u (l.comp (R.T a v))

noncomputable def third (a : V) (l : Dual ℝ Z) : Rows ι κ σ :=
  b.D a (b.unknowns.z l) + b.unknowns.w a l

def equations (R : Triple V Z) : Set (Rows ι κ σ) :=
  {r | (∃ a v l, b.second R a v l = r) ∨ ∃ a l, b.third a l = r}

theorem extend_basis {U I : Type*} [AddCommGroup U] [Module ℝ U]
    (e : Basis I ℝ U) (P : U → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (smul : ∀ c : ℝ, ∀ x, P x → P (c • x))
    (base : ∀ i, P (e i)) (x : U) : P x := by
  have hx : x ∈ Submodule.span ℝ (Set.range e) := by rw [e.span_eq]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨i,rfl⟩ := h; exact base i
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | smul c x _ hx => exact smul c x hx

theorem pure_extend {U I : Type*} [AddCommGroup U] [Module ℝ U]
    (e : Basis I ℝ U) (f : U →ₗ[ℝ] M) [Module ℂ M] [IsScalarTower ℝ ℂ M]
    (p : Weights M) (d : ℕ) (h : ∀ i, p.pure d (f (e i))) (x : U) : p.pure d (f x) := by
  apply extend_basis e (fun x => p.pure d (f x)) _ _ _ h
  · rw [map_zero]; exact Weights.pure.zero p d
  · intro x y hx hy
    rw [map_add]
    exact hx.add hy
  · intro c x hx
    rw [map_smul,← IsScalarTower.algebraMap_smul ℂ c]
    exact hx.smul _

theorem pure_u (l : Dual ℝ V) : (rowWeights degree).pure 2 (b.unknowns.u l) := by
  apply pure_extend b.u
  intro i
  rw [unknowns,make,Basis.constr_basis]
  exact pure_term degree [] (.inl i)

theorem pure_w (a : V) (l : Dual ℝ Z) : (rowWeights degree).pure 1 (b.unknowns.w a l) := by
  apply pure_extend b.z
  intro j
  change (rowWeights degree).pure 1 (b.unknowns.w.flip (b.z j) a)
  apply pure_extend b.v
  intro i
  rw [LinearMap.flip_apply,unknowns,make,Basis.constr_basis,Basis.constr_basis]
  exact pure_term degree [] (.inr (.inl (i,j)))

theorem pure_z (l : Dual ℝ Z) : (rowWeights degree).pure 0 (b.unknowns.z l) := by
  apply pure_extend b.z
  intro j
  rw [unknowns,make,Basis.constr_basis]
  exact pure_term degree [] (.inr (.inr j))

theorem pure_D {d : ℕ} {r : Rows ι κ σ} (h : (rowWeights degree).pure d r) (v : V) :
    (rowWeights degree).pure (1+d) (b.D v r) := by
  let f : V →ₗ[ℝ] Rows ι κ σ := {
    toFun x := b.D x r
    map_add' := by intro x y; rw [map_add,LinearMap.add_apply]
    map_smul' := by intro c x; rw [map_smul,LinearMap.smul_apply]; rfl }
  apply pure_extend b.v f
  intro i
  change (rowWeights degree).pure _ (b.D (b.v i) r)
  rw [D,Basis.constr_basis]
  exact (prepend_raises degree i).pure h

theorem homogeneous_equations (R : Triple V Z) : homogeneous degree (b.equations R) := by
  rintro _ (⟨a,v,l,rfl⟩|⟨a,l,rfl⟩)
  · exact ⟨2,(b.pure_D (b.pure_w a l) v).add (b.pure_u _)⟩
  · exact ⟨1,(b.pure_D (b.pure_z l) a).add (b.pure_w a l)⟩

end Frame
end QINilpotent.PaperII.FiniteType
