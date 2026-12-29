module

public import QINilpotent.PaperII.DoubleWall.Avoid

/-! Paper II §12. An endomorphism commuting with the Clifford
action must send u into the minus eigenspace of every oriented
triple based at u. In the exceptional dimensions their common
minus eigenspace is precisely the real line through u. -/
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
variable (d : Pair G D α) (R : Module.End ℝ (rootSpace G T (-α)))
    (comm : ∀ {Z : V →L[ℝ] V} (z : Z ∈ rootSpace G T (-(α+α))), Commute R (spin d z))

/-- A map commuting with the three restrictions preserves the minus
eigenspace of their product. Keeping the ambient vectors explicit avoids
unfolding the three nested adjoints when checking this argument. -/
private theorem commute_negative {W : Type*} [AddCommGroup W] [Module ℝ W]
    {L : Submodule ℝ W} {a b c r : Module.End ℝ L}
    {A B C : Module.End ℝ W}
    (ha : Commute r a) (hb : Commute r b) (hc : Commute r c)
    (pa : ∀ u, (a u).val = A u.val) (pb : ∀ u, (b u).val = B u.val)
    (pc : ∀ u, (c u).val = C u.val)
    {y z : W} (p : y ∈ L) (q : (r ⟨y,p⟩).val = z) (hx : A (B (C y)) = -y) :
    A (B (C z)) = -z := by
  let x : L := ⟨y,p⟩
  have e : (a * b * c) x = -x := by
    apply Subtype.ext
    rw [mul_apply_eq_comp,mul_apply_eq_comp,pa,pb,pc,Submodule.coe_neg]
    exact hx
  have k := (ha.mul_right hb).mul_right hc
  have h : (a * b * c) (r x) = -r x := by
    rw [← map_neg,← e]
    exact DFunLike.congr_fun k.eq.symm x
  rw [← q]
  have g := congrArg Subtype.val h
  rw [mul_apply_eq_comp,mul_apply_eq_comp,pa,pb,pc,Submodule.coe_neg] at g
  exact g

/-- A fixed vector which is the difference of two minus eigenvectors vanishes. -/
private theorem fixed_component {W : Type*} [AddCommGroup W] [Module ℝ W]
    (a b c : Module.End ℝ W) (x y z : W) (r : ℝ)
    (hx : a (b (c x)) = -x) (hy : a (b (c y)) = -y)
    (hz : a (b (c z)) = z) (e : y = r • x + z) : z = 0 := by
  rw [e,map_add,map_add,map_add,map_smul,map_smul,map_smul,hx,hz,smul_neg,neg_add] at hy
  have h₂ : (2 : ℝ) • z = 0 := by
    rw [two_smul,← eq_neg_iff_add_eq_zero]
    exact add_left_cancel hy
  exact (smul_eq_zero.mp h₂).resolve_left two_ne_zero

include comm

theorem Triple.negative (t : Triple G α X A B C) :
    cliff A (cliff B (cliff C (R ⟨X,t.u.1⟩).val)) = -(R ⟨X,t.u.1⟩).val :=
  commute_negative (comm t.a.1) (comm t.b.1) (comm t.c.1)
    (spin_apply d t.a.1) (spin_apply d t.b.1) (spin_apply d t.c.1)
    t.u.1 rfl (t.volume d)

omit comm in
include d in
theorem Pair.expand (h : 3 < multiplicity G (α+α)) (u : UnitLowering G α X)
    (v : Y ∈ rootSpace G T (-α)) : Y = dot α X Y • X + cliff (cross X Y) X := by
  obtain ⟨A,a⟩ := unit_exists d.long
  obtain ⟨B,b,o⟩ := second_unit d.long (by omega) A
  obtain ⟨C,t⟩ := d.triple u a b o
  obtain ⟨W,f⟩ := d.fourth h A B C
  exact t.expand d f v

theorem Pair.scalar_at (h : 3 < multiplicity G (α+α)) (u : UnitLowering G α X) :
    ∃ r : ℝ, R ⟨X,u.1⟩ = r • (⟨X,u.1⟩ : rootSpace G T (-α)) := by
  refine ⟨dot α X (R ⟨X,u.1⟩).val,Subtype.ext ?_⟩
  rw [Submodule.coe_smul_of_tower]
  have e := d.expand h u (R ⟨X,u.1⟩).property
  refine e.trans (add_eq_left.mpr ?_)
  by_cases n : cross X (R ⟨X,u.1⟩).val = 0
  · rw [n,map_zero,LinearMap.zero_apply]
  obtain ⟨P,Q,S,l,g⟩ := d.perp_product h u (d.long_mem u.1 (R ⟨X,u.1⟩).property) n
  exact fixed_component (cliff P) (cliff Q) (cliff S) X _ _ _
    (l.volume d) (l.negative d R comm) g e

theorem Pair.scalar_commutant (h : 3 < multiplicity G (α+α)) :
    ∃ r : ℝ, R = r • LinearMap.id := by
  obtain ⟨X,u⟩ := unit_exists d.short
  obtain ⟨r,e⟩ := d.scalar_at R comm h u
  let U : rootSpace G T (-α) := ⟨X,u.1⟩
  refine ⟨r,LinearMap.ext fun Y => ?_⟩
  let z := d.long_mem u.1 Y.property
  have a : Y = dot α X Y.val • U + spin d z U := Subtype.ext (d.expand h u Y.property)
  have k : R (spin d z U) = spin d z (R U) := DFunLike.congr_fun (comm z).eq U
  change R U = r • U at e
  change R Y = r • Y
  rw [a,map_add,map_smul,k,e,map_smul,smul_comm (dot α X Y.val),smul_add]

end QINilpotent.PaperII.DoubleWall
