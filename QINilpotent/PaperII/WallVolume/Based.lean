module

public import QINilpotent.PaperII.DoubleWall.Squares
public import QINilpotent.PaperII.WallVolume.Member

/-! Removing the sign on the highest line. -/
@[expose] public section
namespace QINilpotent.PaperII.WallVolume
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U R₀ : V →L[ℝ] V}

structure Based (M : Subgroup (V ≃ₗ[ℝ] V)) (Y : T) (μ α : T →ₗ[ℝ] ℝ)
    (X : V →L[ℝ] V) : Prop extends Member M Y α X where
  top : ∀ x ∈ hSpace T μ, X x = x

theorem Based.mul (a : Based M Y μ α X) (b : Based M Y μ α U) :
    Based M Y μ α (X*U) :=
  ⟨a.toMember.mul b.toMember,fun x hx => by rw [mul_apply_eq_comp,b.top x hx,a.top x hx]⟩

theorem Based.adj (a : Based M Y μ α X) : Based M Y μ α (X†) := by
  refine ⟨a.toMember.adj,fun x hx => ?_⟩
  have eq := congrArg (fun A : V →L[ℝ] V => A x) (mem_K.mp a.normal.orthogonal).2
  change (X†) (X x) = x at eq
  rwa [a.top x hx] at eq

theorem Member.top_sign (a : Member M Y α X) (d : ActivePair M Y μ α)
    (hx : x ∈ hSpace T μ) : X x = x ∨ X x = -x := by
  by_cases n : x = 0
  · exact .inl (by rw [n,map_zero])
  have h : X x ∈ hSpace T μ := by
    have e := a.normal.horizontal hx
    rwa [show a.normal.twist μ = μ from FaceOrbit.fixes d.toGenerated a.chamber] at e
  obtain ⟨t,ht⟩ := exists_smul_eq_of_finrank_eq_one d.line
    (x := (⟨x,hx⟩ : hSpace T μ)) (fun e => n (congrArg Subtype.val e)) ⟨X x,h⟩
  have eq : X x = t • x := (congrArg Subtype.val ht).symm
  have u := orthogonal_norm (mem_K.mp a.normal.orthogonal).2 x
  rw [eq,norm_smul,Real.norm_eq_abs] at u
  have z : |t| = 1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr n) (u.trans (one_mul _).symm)
  rcases le_total 0 t with p|p
  · rw [abs_of_nonneg p] at z
    exact .inl (by rw [eq,z,one_smul])
  · rw [abs_of_nonpos p,neg_eq_iff_eq_neg] at z
    exact .inr (by rw [eq,z,neg_one_smul])

theorem based_of_fixed (a : Member M Y α X) (d : ActivePair M Y μ α)
    (hx : x ∈ hSpace T μ) (n : x ≠ 0) (e : X x = x) : Based M Y μ α X := by
  refine ⟨a, fun y hy => ?_⟩
  obtain ⟨t,ht⟩ := exists_smul_eq_of_finrank_eq_one d.line
    (x := (⟨x,hx⟩ : hSpace T μ)) (fun e => n (congrArg Subtype.val e)) ⟨y,hy⟩
  rw [← show t • x = y from congrArg Subtype.val ht,map_smul,e]

theorem Member.normalise (a : Member (fullGroup H.horizontal) Y α X)
    (d : ActivePair (fullGroup H.horizontal) Y μ α) :
    Based (fullGroup H.horizontal) Y μ α X ∨ Based (fullGroup H.horizontal) Y μ α (-X) := by
  obtain ⟨x,hx,n⟩ := mem_weights.mp d.highest.occurs
  rcases a.top_sign d hx with e|e
  · exact .inl (based_of_fixed a d hx n e)
  · exact .inr (based_of_fixed a.neg d hx n (by rw [neg_apply,e,neg_neg]))

end QINilpotent.PaperII.WallVolume
