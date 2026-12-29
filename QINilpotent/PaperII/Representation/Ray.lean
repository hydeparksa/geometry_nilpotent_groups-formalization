module

public import QINilpotent.PaperII.Representation.Weights

/-! Positive rays of highest vectors. The closed stabiliser condition is
expressed by the norm and remains meaningful even at a singular operator. -/
@[expose] public section
namespace QINilpotent.PaperII.Representation
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {ρ : Rep G W} {v w : W} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ}

structure Ray (ρ : Rep G W) (D : T) (μ : T →ₗ[ℝ] ℝ) (w : W) : Prop where
  unit : ‖w‖ = 1
  eigen : w ∈ weight (ρ.axis T) μ
  raises : ∀ ⦃X⦄, X ∈ raising G D → ρ.d X w = 0
  neutral : ∀ ⦃X⦄, X ∈ skewCentraliser G T → ρ.d X w = 0

def onRay (ρ : Rep G W) (w : W) := {A | ρ.act A w = ‖ρ.act A w‖ • w}

theorem Ray.ne (h : Ray ρ D μ w) : w ≠ 0 := norm_ne_zero_iff.mp (by rw [h.unit]; exact one_ne_zero)

theorem closed_onRay (ρ : Rep G W) (w : W) : IsClosed (onRay ρ w) :=
  isClosed_eq (ρ.vector_cont w) ((ρ.vector_cont w).norm.smul continuous_const)

theorem mul_onRay (a : A ∈ operators G) (b : B ∈ operators G) (m : A ∈ onRay ρ w)
    (n : B ∈ onRay ρ w) : A*B ∈ onRay ρ w := by
  change ρ.act A w = _ at m
  change ρ.act B w = _ at n
  change ρ.act (A*B) w = _
  rw [ρ.product a b,n,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    mul_smul,← m]

theorem Ray.exp_onRay (h : Ray ρ D μ w) (hg : ClosedGroup G) (x : X ∈ alg G)
    {r : ℝ} (e : ρ.d X w = r • w) : NormedSpace.exp X ∈ onRay ρ w := by
  change ρ.act (NormedSpace.exp X) w = ‖ρ.act (NormedSpace.exp X) w‖ • w
  rw [exp_as_flow,ρ.eigen hg x e,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    h.unit,mul_one]

theorem Ray.neutral_eigen (h : Ray ρ D μ w) (t : Torus G T) (hg : ClosedGroup G)
    (p : PolarGroup G) (x : X ∈ rootSpace G T 0) : ∃ r : ℝ, ρ.d X w = r • w := by
  rw [← t.neutral_sum hg p] at x
  obtain ⟨H,d,Y,y,rfl⟩ := Submodule.mem_sup.mp x
  refine ⟨μ ⟨H,d⟩,?_⟩
  rw [map_add]
  change ρ.d H w + ρ.d Y w = _
  rw [h.neutral y,add_zero]
  exact mem_weight_rep.mp h.eigen ⟨H,d⟩

theorem Ray.ray_lift (h : Ray ρ D μ w) (t : Torus G T) (hg : ClosedGroup G)
    (p : PolarGroup G) (r : Regular G D) (a : A ∈ principal G) :
    ∃ B ∈ principal (K G), B† * A ∈ onRay ρ w := by
  refine compact_lift t hg p r (closed_onRay ρ w) (fun _ x _ y => mul_onRay x y) ?_ ?_ a
  · intro X x
    obtain ⟨s,e⟩ := h.neutral_eigen t hg p x
    exact h.exp_onRay hg x.1 e
  · intro X x
    exact h.exp_onRay hg (raising_le _ _ x) (r := 0) (by rw [h.raises x,zero_smul])

theorem Ray.compact (h : Ray ρ D μ w) (t : Torus G T) (hg : ClosedGroup G)
    (p : PolarGroup G) (r : Regular G D) (a : A ∈ principal G) :
    ∃ B ∈ principal (K G), ρ.act A w = ‖ρ.act A w‖ • ρ.act B w := by
  obtain ⟨B,b,e⟩ := h.ray_lift t hg p r a
  have k := principal_sub _ b
  have l := adj_K k
  have f : ρ.act (B† * A) w = ‖ρ.act (B† * A) w‖ • w := e
  have g := congrArg (ρ.act B) f
  rw [← ρ.product (mem_K.mp k).1 (operators_mul (mem_K.mp l).1 (principal_sub _ a)),
    ← mul_assoc,K_mul_adj k,one_mul,map_smul,ρ.product (mem_K.mp l).1 (principal_sub _ a),
    ρ.norm l] at g
  exact ⟨B,b,g⟩

theorem Ray.translated (h : Ray ρ D μ w) (t : Torus G T) (hg : ClosedGroup G)
    (n : Normalises G T A) (k : Keeps (raising G D) A) :
    Ray ρ D (n.twist μ) (ρ.act A w) := by
  refine ⟨(ρ.norm n.orthogonal w).trans h.unit,Rep.twist t hg n h.eigen,?_,?_⟩
  · intro X x
    have e := k.adjoint n.orthogonal x
    have f := ρ.d_rotate hg n.orthogonal (raising_le _ _ e) w
    rwa [cancel_rot n.orthogonal,h.raises e,map_zero] at f
  · intro X x
    have m := n.adjoint.root hg x.1
    have z : n.adjoint.twist 0 = 0 := by ext H; rw [n.adj_twist]; rfl
    rw [z] at m
    have s : rot (A†) X ∈ skewCentraliser G T :=
      ⟨m,hg.skew_iff.mpr ⟨m.1,by rw [rot_adj,(hg.skew_iff.mp x.2).2,map_neg]⟩⟩
    have f := ρ.d_rotate hg n.orthogonal m.1 w
    rwa [cancel_rot n.orthogonal,h.neutral s,map_zero] at f

theorem Ray.compact_intermediate (h : Ray ρ D μ w) (t : Torus G T) (hg : ClosedGroup G)
    (p : PolarGroup G) (r : Regular G D) (i : Intermediate G H) (a : A ∈ operators H) :
    ∃ B ∈ operators (K H), ρ.act A w = ‖ρ.act A w‖ • ρ.act B w := by
  obtain ⟨B,b,C,c,m,rfl⟩ := t.factor_intermediate hg p r i a
  obtain ⟨n,k⟩ := mem_Mstar.mp c
  obtain ⟨L,l,e⟩ := (h.translated t hg n k).compact t hg p r b
  have q : C ∈ operators (K H) := mem_K.mpr ⟨m,(mem_K.mp n.orthogonal).2⟩
  refine ⟨_,operators_mul (i.orthogonal.includes l) q,?_⟩
  rw [ρ.product (principal_sub _ b) (mem_K.mp n.orthogonal).1,
    ρ.product (mem_K.mp (principal_sub _ l)).1 (mem_K.mp n.orthogonal).1]
  exact e

end QINilpotent.PaperII.Representation
