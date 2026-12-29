module

public import QINilpotent.PaperII.Homology.Sum

/-! All the tests of red:ce may be treated as single coefficients,
using direct sums and the trivial representation in degree zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Homology
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Cartan
open scoped RealInnerProductSpace InnerProduct ContDiff

universe u

variable {G L : Type*} {V : Type u} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}

def trivialRep (H : Stratified e D i c) (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] : Rep (fullGroup H.horizontal) W where
  act _ := 1
  smooth := contDiff_const
  one := rfl
  mul := fun _ _ _ _ => (one_mul _).symm
  adj _ := by simp

theorem trivial_tested (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] : Tested H (trivialRep H W) :=
  fun w ℓ => ⟨_,HomologyTest.const (ℓ w),fun _ _ _ => rfl⟩

theorem realise_test (p : PolarGroup (fullGroup H.horizontal))
    {P : (L →L[ℝ] L) → ℝ} (t : HomologyTest e D P) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (ρ : Rep (fullGroup H.horizontal) W) (w : W) (ℓ : Dual ℝ W),
      Tested H ρ ∧ Coefficient H ρ w ℓ P := by
  induction t with
  | const s =>
    let W := EuclideanSpace ℝ (ULift.{u} Unit)
    let w : W := WithLp.toLp 2 (fun _ => s)
    let ℓ : Dual ℝ W :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := ULift.{u} Unit) (ULift.up ())).toLinearMap
    exact ⟨W,inferInstance,inferInstance,inferInstance,_,w,ℓ,trivial_tested W,fun _ _ _ => rfl⟩
  | @coeff n j C α hc ha wc wa =>
    obtain ⟨W,ng,ip,fd,σ,q,h⟩ := words_exist e i c
    obtain ⟨w,ℓ,m⟩ := coefficient p h (n := n) (j := j) (C := C) (α := α) ⟨hc,wc⟩ ⟨ha,wa⟩
    exact ⟨classes H q n j,inferInstance,inferInstance,inferInstance,_,w,ℓ,tested p h n j,m⟩
  | add _ _ u v =>
    obtain ⟨W,ng,ip,fd,ρ,w,ℓ,h,m⟩ := u
    obtain ⟨Z,nz,iz,fz,τ,z,f,k,r⟩ := v
    obtain ⟨x,g,s⟩ := m.add r
    exact ⟨WithLp 2 (W × Z),inferInstance,inferInstance,inferInstance,_,x,g,h.plus k,s⟩
  | smul a _ u =>
    obtain ⟨W,ng,ip,fd,ρ,w,ℓ,h,m⟩ := u
    exact ⟨W,ng,ip,fd,ρ,w,_,h,m.smul a⟩

end QINilpotent.PaperII.Homology
