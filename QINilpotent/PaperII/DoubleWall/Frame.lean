module

public import QINilpotent.PaperII.DoubleWall.Fourth

/-! Paper II §12. Construct the long units used in the dimension
argument by taking kernels of the coordinate maps. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable {C W : V →L[ℝ] V}

theorem kernel_unit {S : Type*} [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
    (p : β ∈ positive G D) (g : rootSpace G T (-β) →ₗ[ℝ] S)
    (h : finrank ℝ S < multiplicity G β) :
    ∃ Z : rootSpace G T (-β), UnitLowering G β Z.val ∧ g Z = 0 := by
  have n : LinearMap.ker g ≠ ⊥ := fun e =>
    h.not_ge (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp e))
  obtain ⟨Z,z,nz⟩ := (LinearMap.ker g).ne_bot_iff.mp n
  have b := Strings.normalise (ne_of_positive p) Z.property (fun e => nz (Subtype.ext e))
  exact ⟨(Real.sqrt (dot β Z.val Z.val))⁻¹ • Z,b,by
    rw [map_smul,LinearMap.mem_ker.mp z,smul_zero]⟩

theorem second_unit (p : β ∈ positive G D) (h : 1 < multiplicity G β) (A : V →L[ℝ] V) :
    ∃ B, UnitLowering G β B ∧ dot β A B = 0 := by
  obtain ⟨B,b,o⟩ := kernel_unit p ((dot β A).domRestrict _) (by rwa [finrank_self])
  exact ⟨_,b,o⟩

noncomputable def readings (G : Subgroup (V ≃ₗ[ℝ] V)) (β : T →ₗ[ℝ] ℝ)
    (A B C : V →L[ℝ] V) : rootSpace G T (-β) →ₗ[ℝ] ℝ × ℝ × ℝ :=
  ((dot β A).prod ((dot β B).prod (dot β C))).domRestrict _

variable (t : Triple G α X A B C)
include t

theorem Triple.coords (i j k : ℝ) :
    ∃ Z : rootSpace G T (-(α+α)), Z.val = i • A + j • B + k • C ∧
      readings G (α+α) A B C Z = (i,j,k) := by
  refine ⟨⟨i • A + j • B + k • C,Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ t.a.1) (Submodule.smul_mem _ _ t.b.1))
      (Submodule.smul_mem _ _ t.c.1)⟩,rfl,?_⟩
  change (dot _ A (i • A + j • B + k • C),dot _ B (i • A + j • B + k • C),
    dot _ C (i • A + j • B + k • C)) = _
  simp only [map_add,map_smul,smul_eq_mul,t.a.2,t.b.2,t.c.2,dot_symm _ B A,
    dot_symm _ C A,dot_symm _ C B,t.ab,t.ac,t.bc,mul_zero,mul_one,add_zero,zero_add]

theorem Triple.onto : Function.Surjective (readings G (α+α) A B C) := by
  rintro ⟨i,j,k⟩
  obtain ⟨Z,_,e⟩ := t.coords i j k
  exact ⟨Z,e⟩

theorem Triple.resolve (h : multiplicity G (α+α) = 3) (z : Z ∈ rootSpace G T (-(α+α))) :
    Z = dot (α+α) A Z • A + dot (α+α) B Z • B + dot (α+α) C Z • C := by
  have i := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_prod,finrank_prod,finrank_self]; exact h)).mpr t.onto
  obtain ⟨W,k,e⟩ := t.coords (dot (α+α) A Z) (dot (α+α) B Z) (dot (α+α) C Z)
  have f : W = ⟨Z,z⟩ := i e
  exact (congrArg Subtype.val f).symm.trans k

theorem Triple.three : 3 ≤ multiplicity G (α+α) := by
  have s := t.onto
  have h := LinearMap.finrank_le_finrank_of_surjective s
  rw [finrank_prod,finrank_prod,finrank_self] at h
  exact h

omit t in
theorem Pair.fourth (d : Pair G D α) (h : 3 < multiplicity G (α+α))
    (A B C : V →L[ℝ] V) :
    ∃ W, Fourth G α A B C W := by
  obtain ⟨W,w,o⟩ := kernel_unit d.long (readings G (α+α) A B C)
    (by rw [finrank_prod,finrank_prod,finrank_self]; exact h)
  refine ⟨_,w,?_,?_,?_⟩
  · rw [dot_symm]; exact congrArg Prod.fst o
  · rw [dot_symm]; exact congrArg (fun z => z.2.1) o
  · rw [dot_symm]; exact congrArg (fun z => z.2.2) o

end QINilpotent.PaperII.DoubleWall
