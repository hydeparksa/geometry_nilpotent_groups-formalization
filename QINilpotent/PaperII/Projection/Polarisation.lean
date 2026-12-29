module

public import QINilpotent.PaperII.Projection.Rank

/-! Polarise first in the two vectors of the plane and then
in the parameters. The resulting two identities are exactly the
real and imaginary equations for a compatible functional. -/
@[expose] public section
namespace QINilpotent.PaperII.Projection
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open QINilpotent.PaperII.Moments
open PlaneCR
open PowerSum Complex Graph
open scoped RealInnerProductSpace

variable {V E Z : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup Z] [Module ℝ Z]
    {X : Z →ₗ[ℝ] V →ₗ[ℝ] E} {x y : V} {T : ℂ →L[ℝ] V}

structure Pair (T : ℂ →L[ℝ] V) : Prop where
  first : ‖T 1‖ = 1
  second : ‖T I‖ = 1
  orthogonal : ⟪T 1,T I⟫ = 0

theorem Scaled.pair (h : Scaled X) (p : Pair T) (z : Z) :
    ‖X z (T 1)‖ ^ 2 = ‖X z (T I)‖ ^ 2 ∧ ⟪X z (T 1),X z (T I)⟫ = 0 := by
  by_cases n : z = 0
  · simp [n]
  obtain ⟨d,_,w⟩ := h z n
  constructor
  · rw [w,w,p.first,p.second]
  have a := w (T 1 + T I)
  rw [map_add,norm_add_sq_real,norm_add_sq_real,p.orthogonal,w,w] at a
  linarith

theorem Scaled.polarise (h : Scaled X) (p : Pair T) (z b : Z) :
    ⟪X z (T 1),X b (T I)⟫ = -⟪X z (T I),X b (T 1)⟫ ∧
    ⟪X z (T I),X b (T I)⟫ = ⟪X z (T 1),X b (T 1)⟫ := by
  obtain ⟨a,u⟩ := h.pair p z
  obtain ⟨c,v⟩ := h.pair p b
  obtain ⟨q,r⟩ := h.pair p (z+b)
  simp only [map_add,LinearMap.add_apply,inner_add_left,inner_add_right,norm_add_sq_real] at q r
  rw [u,v,real_inner_comm (X z (T I)) (X b (T 1))] at r
  constructor <;> linarith

noncomputable def test (v w : E) : E →L[ℝ] ℂ :=
  ofRealCLM.comp (innerSL ℝ v) + I • (ofRealCLM.comp (innerSL ℝ w))

theorem test_re (v w x : E) : (test v w x).re = ⟪v,x⟫ := by simp [test]

theorem test_im (v w x : E) : (test v w x).im = ⟪w,x⟫ := by simp [test]

theorem Scaled.compatible (h : Scaled X) (p : Pair T) (z : Z) :
    Compatible X T (test (X z (T 1)) (X z (T I))) := by
  intro b
  rw [smul_eq_mul,Complex.ext_iff,I_mul_re,I_mul_im,test_re,test_im,test_im,test_re]
  exact h.polarise p z b

def annihilator (X : Z →ₗ[ℝ] V →ₗ[ℝ] E) (T : ℂ →L[ℝ] V) : Submodule ℝ (E →L[ℝ] ℂ) where
  carrier := {ℓ | Compatible X T ℓ}
  zero_mem' z := by simp
  add_mem' {a b} h k z := by
    change Compatible X T a at h
    change Compatible X T b at k
    change a _ + b _ = I • (a _ + b _)
    rw [h z,k z,smul_add]
  smul_mem' r a h z := by
    change Compatible X T a at h
    change r • a _ = I • r • a _
    rw [h z,smul_comm r I]

theorem Scaled.separates (h : Scaled X) (p : Pair T) {w : E} (n : w ≠ 0) :
    ∃ ℓ : annihilator X T, ℓ.val w ≠ 0 := by
  by_contra! a
  have b : test w 0 ∈ annihilator X T := by
    intro z
    have d := a ⟨_,h.compatible p z⟩
    change test (X z (T 1)) (X z (T I)) w = 0 at d
    rw [Complex.ext_iff,test_re,test_im,zero_re,zero_im] at d
    rw [smul_eq_mul,Complex.ext_iff,I_mul_re,I_mul_im,test_re,test_im,test_im,test_re,
      real_inner_comm _ w,real_inner_comm (X z (T 1)) w]
    simp [d.1,d.2]
  have z : test w 0 w = 0 := a ⟨_,b⟩
  have t := congrArg Complex.re z
  rw [test_re,real_inner_self_eq_norm_sq,zero_re] at t
  exact (sq_pos_of_pos (norm_pos_iff.mpr n)).ne' t

end QINilpotent.PaperII.Projection
