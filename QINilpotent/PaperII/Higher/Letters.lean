module

public import QINilpotent.PaperII.Higher.Exterior
public import QINilpotent.PaperII.Higher.Bracket

/-! Encoding the parity of the loss by a shifted torus element. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}

def EvenLoss (J : Set (T →ₗ[ℝ] ℝ)) (ξ : T →ₗ[ℝ] ℝ) :=
  ∃ η ∈ AddSubmonoid.closure J, ξ = η + η

noncomputable def shift (μ : T →ₗ[ℝ] ℝ) (b : ℕ) (H : T) : V →L[ℝ] V :=
  Real.exp ((b:ℝ)-μ H) • flow H.val 1

namespace Signs
variable (s : Signs M μ J A b H)
include s

theorem word (w : Word M μ J ν x) :
    ∃ k : ℕ, (b:ℝ)-μ H + ν H = (k:ℝ) ∧ A x = (-1:ℝ)^k • x := by
  induction w with
  | start m => exact ⟨b,sub_add_cancel _ _,s.top _ m⟩
  | @lower ν x α X w a h ih =>
    obtain ⟨k,t,v⟩ := ih
    obtain ⟨l,r,c⟩ := s.lower α a
    refine ⟨l+k,?_,?_⟩
    · rw [LinearMap.sub_apply,Nat.cast_add]
      linarith
    rw [← rot_apply s.compact,c X h,v,smul_apply,map_smul,smul_smul,pow_add]

theorem letter (w : Word M μ J ν x) : joint A (shift μ b H) x := by
  obtain ⟨k,t,v⟩ := s.word w
  refine ⟨k,v,?_⟩
  rw [Cut.mem_eig,shift,smul_apply,flow_eigen (mem_hSpace.mp w.weight _),
    one_mul,smul_smul,← Real.exp_add,t]

theorem loss (v : ξ ∈ AddSubmonoid.closure J) : ∃ k : ℕ, -ξ H = (k:ℝ) := by
  induction v using AddSubmonoid.closure_induction with
  | mem α a =>
    obtain ⟨k,t,_⟩ := s.lower _ a
    exact ⟨k,t⟩
  | zero => exact ⟨0,by simp⟩
  | add α β _ _ a g =>
    obtain ⟨k,r⟩ := a
    obtain ⟨l,u⟩ := g
    exact ⟨k+l,by rw [LinearMap.add_apply,Nat.cast_add,← r,← u,neg_add]⟩

theorem even (v : EvenLoss J ξ) (p : Even n) :
    ∃ k : ℕ, Even k ∧ (n:ℝ)*((b:ℝ)-μ H) + ((n:ℝ) • μ - ξ) H = (k:ℝ) := by
  obtain ⟨η,m,rfl⟩ := v
  obtain ⟨k,t⟩ := s.loss m
  refine ⟨n*b+(k+k),(p.mul_right _).add ⟨k,rfl⟩,?_⟩
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.add_apply]
  push_cast
  rw [← t]
  ring

end Signs

end QINilpotent.PaperII.Higher
