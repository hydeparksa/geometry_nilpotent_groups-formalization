module

public import QINilpotent.PaperII.HighestGraph.Raising

/-! The graph contains just one highest line. Every non-empty word has strictly smaller eigenvalue. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {E : Type*} [LieRing E] [LieAlgebra ℝ E]
    {P : PeriodicModel.Pair ℝ E} {q : ℝ} {a b : E}
namespace Frame
variable (f : Frame P U q) (d : Data M D α U) (h : Summit M D μ x) (t : μ (coroot α) = q)

noncomputable def axisPair (u : U) : Module.End ℝ (E × V) :=
  act ⁅f.R u,f.F u⁆ (br ((d.lower u)†) (d.lower u))

theorem shift (e : ‖u‖ = 1) (w : U) (z : E × V) :
    f.axisPair d u (act (f.F w) (d.lower w) z) =
    (-2 : ℝ) • act (f.F w) (d.lower w) z + act (f.F w) (d.lower w) (f.axisPair d u z) := by
  rw [axisPair,commute,f.mixed,d.mixedParameter_lower,mixedParameter_same u e,map_smul,
    map_smul]
  congr 1
  exact Prod.ext (smul_lie _ _ _) rfl

include h t

theorem weight_word (e : ‖u‖ = 1) (l : List U) :
    f.axisPair d u (f.descend d x l) = (q - 2 * l.length) • f.descend d x l := by
  induction l with
  | nil =>
    simp only [descend,axisPair,f.weight_pair d h t,real_inner_self_eq_norm_sq,e,one_pow,
      one_mul,List.length_nil,Nat.cast_zero,mul_zero,sub_zero]
  | cons w l ih =>
    rw [descend,f.shift d e,ih,map_smul,List.length_cons,Nat.cast_add,Nat.cast_one]
    module

theorem projection {r : ℝ} (g : (r • f.p,y) ∈ f.graph d x) : ⟪x,y⟫ = r := by
  obtain ⟨u,e⟩ := d.parameter
  let A := LieAlgebra.ad ℝ E ⁅f.R u,f.F u⁆
  let R := A.eigenspace q
  let Z := ⨆ s ∈ ({q}ᶜ : Set ℝ), A.eigenspace s
  have dis : Disjoint R Z := (End.eigenspaces_iSupIndep A).disjoint_biSup (by simp)
  have incl : ∀ z ∈ f.graph d x, z.1 - ⟪x,z.2⟫ • f.p ∈ Z := by
    intro z k
    induction k using Submodule.span_induction with
    | mem z b =>
      obtain ⟨l,rfl⟩ := b
      cases l with
      | nil =>
        simp only [descend,real_inner_self_eq_norm_sq,h.unit,one_pow,one_smul,sub_self]
        exact Z.zero_mem
      | cons w l =>
        have ne : q - 2 * ((w::l).length : ℝ) ∈ ({q}ᶜ : Set ℝ) := by
          simp
          positivity
        have m : (f.descend d x (w::l)).1 ∈ A.eigenspace (q - 2 * ((w::l).length : ℝ)) :=
          End.mem_eigenspace_iff.mpr (congrArg Prod.fst (f.weight_word d h t e (w::l)))
        have zero : ⟪x,(f.descend d x (w::l)).2⟫ = 0 := by
          change ⟪x,d.lower w _⟫ = 0
          rw [← ContinuousLinearMap.adjoint_inner_left,d.kills h,inner_zero_left]
        rw [zero,zero_smul,sub_zero]
        exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ne m)
    | zero => simp
    | add z w _ _ a b =>
      rw [Prod.fst_add,Prod.snd_add,inner_add_right,add_smul,add_sub_add_comm]
      exact Z.add_mem a b
    | smul s z _ a =>
      rw [Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,mul_smul,← smul_sub]
      exact Z.smul_mem s a
  have p : f.p ∈ R := by
    apply End.mem_eigenspace_iff.mpr
    change ⁅⁅f.R u,f.F u⁆,f.p⁆ = q • f.p
    rw [f.weight,real_inner_self_eq_norm_sq,e,one_pow,one_mul]
  have z : r • f.p - ⟪x,y⟫ • f.p = 0 :=
    Submodule.disjoint_def.mp dis _ (R.sub_mem (R.smul_mem r p) (R.smul_mem _ p)) (incl _ g)
  rw [← sub_smul] at z
  exact (sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_right f.live)).symm

theorem joined (g : (f.p,(0:V)) ∈ f.graph d x) : False := by
  have p := f.projection d h t (r := 1) (y := 0) (by rwa [one_smul])
  simp at p

theorem orthogonal (g : (0,y) ∈ f.graph d x) : ⟪x,y⟫ = 0 :=
  f.projection d h t (r := 0) (by rwa [zero_smul])

end Frame

end QINilpotent.PaperII.RankOne
