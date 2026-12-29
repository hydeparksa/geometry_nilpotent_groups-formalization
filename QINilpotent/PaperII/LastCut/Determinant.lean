module

public import QINilpotent.PaperII.LastCut.Complex

/-! Two determinant identities for computing the parity of the volume after the cut. -/
@[expose] public section
namespace QINilpotent.PaperII.LastCut
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall Edge WallVolume WallClass

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {P Q R : Submodule ℝ L} {s : ℕ}

theorem split_det (h : P ⊔ Q = R) (k : Disjoint P Q) (A : L →L[ℝ] L)
    (F : Module.End ℝ P) (G : Module.End ℝ Q) (W : Module.End ℝ R)
    (f : ∀ x : P, (F x).val = A x.val) (g : ∀ x : Q, (G x).val = A x.val)
    (w : ∀ x : R, (W x).val = A x.val) :
    LinearMap.det W = LinearMap.det F * LinearMap.det G := by
  let j : (P × Q) →ₗ[ℝ] R :=
    (Submodule.inclusion (le_sup_left.trans h.le)).coprod (Submodule.inclusion (le_sup_right.trans h.le))
  have b : Function.Bijective j := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      rintro ⟨x,y⟩ e
      have z : x.val + y.val = 0 := congrArg Subtype.val e
      obtain ⟨u,v⟩ := Submodule.disjoint_iff_add_eq_zero.mp k x.property y.property z
      exact Prod.ext (Subtype.ext u) (Subtype.ext v)
    · intro z
      obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp (h.ge z.property)
      exact ⟨(⟨x,hx⟩,⟨y,hy⟩),Subtype.ext e⟩
  let e := LinearEquiv.ofBijective j b
  have t : W = e.toLinearMap ∘ₗ F.prodMap G ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := e.surjective x
    change W (e z) = e (F.prodMap G (e.symm (e z)))
    rw [e.symm_apply_apply]
    apply Subtype.ext
    rw [w]
    change A (z.1.val + z.2.val) = (F z.1).val + (G z.2).val
    rw [map_add,f,g]
  rw [t,LinearMap.det_conj,LinearMap.det_prodMap]

omit [FiniteDimensional ℝ L] in
theorem diag_det (b : Basis (Fin s) ℝ L) (A : Module.End ℝ L)
    (r : ℝ) (v : Fin s → ℕ) (h : ∀ a, A (b a) = r^(v a) • b a) :
    LinearMap.det A = r ^ ∑ a, v a := by
  have t : LinearMap.toMatrix b b A = Matrix.diagonal (fun a => r^(v a)) := by
    ext i j
    rw [LinearMap.toMatrix_apply,h,map_smul,b.repr_self,Matrix.diagonal_apply]
    by_cases e : i = j
    · subst i; simp
    simp [e]
  rw [← LinearMap.det_toMatrix b,t,Matrix.det_diagonal,Finset.prod_pow_eq_pow_sum]

end QINilpotent.PaperII.LastCut
