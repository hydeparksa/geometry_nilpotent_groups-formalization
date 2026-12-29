module

public import QINilpotent.PaperII.Orbit.Extension

/-! A highest weight vanishing on the derived torus has no lowered
vectors. All its translates are then already invariant under the component. -/
@[expose] public section
namespace QINilpotent.PaperII.Orbit
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F W : Submodule ℝ V}

theorem sharp_derived (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (a : X ∈ rootSpace G T (-α)) (x : X ≠ 0) : (sharp T α).val ∈ derived (alg G) := by
  have m := mem_derived (adj_alg hg p a.1) a.1
  rw [t.root_commutator hg p a] at m
  have z := (derived (alg G)).smul_mem (frob X X)⁻¹ m
  rwa [inv_smul_smul₀ (frob_pos x).ne'] at z

theorem kills_lowering (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (u : Highest G D μ) (k : ∀ H : T, H.val ∈ derived (alg G) → μ H = 0)
    (a : X ∈ lowering G D) (b : x ∈ hSpace T μ) : X x = 0 := by
  unfold lowering at a
  induction a using raising_induction with
  | zero => rfl
  | add X Y _ _ v w => change X x + Y x = 0; rw [v,w,add_zero]
  | mem β h Y y =>
    by_cases z : Y = 0
    · rw [z]; rfl
    have q : 0 < (-β) D := by rwa [LinearMap.neg_apply,← map_neg]
    have w : Y ∈ rootSpace G T (-(-β)) := by rwa [neg_neg]
    have e := (t.red_norm hg p q w b (fun _ f => u.kills f b)).2
    rw [k _ (sharp_derived t hg p w z),mul_zero,zero_mul] at e
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp e)

theorem invariant_highest (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (u : Highest G D μ)
    (k : ∀ H : T, H.val ∈ derived (alg G) → μ H = 0) :
    cyclic G (hSpace T μ) = hSpace T μ := by
  have e : alg G ≤ preserving (hSpace T μ) := by
    rw [← t.triangular hg r]
    refine sup_le (sup_le ?_ (fun _ a => preserves_neutral a)) ?_
    · intro X a x b
      rw [kills_lowering t hg p u k a b]
      exact Submodule.zero_mem _
    · intro X a x b
      rw [u.kills a b]
      exact Submodule.zero_mem _
  exact le_antisymm (cyclic_le fun _ a => preserves_principal hg e a) (le_cyclic _ _)

theorem invariant_translate (u : F ∈ tops G D E) (h : cyclic G E = E) : cyclic G F = F := by
  obtain ⟨A,a,rfl⟩ := u
  rw [← push_cyclic (mem_K.mp (mem_Mstar.mp a).1.orthogonal).1,h]

theorem raising_trivial (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (hi : Adapted.Irreducible G) (u : Highest G D μ)
    (e : cyclic G (hSpace T μ) = hSpace T μ) : raising G D = ⊥ := by
  apply eq_bot_iff.mpr
  intro X x
  have a : (⊤ : Submodule ℝ V) ≤ LinearMap.ker X.toLinearMap := by
    rw [← summand_span t hg p r hi u]
    refine iSup_le fun F => iSup_le fun h => ?_
    rw [invariant_translate h e]
    obtain ⟨ν,v,rfl⟩ := translated_weight u h
    exact fun _ y => v.kills x y
  rw [Submodule.mem_bot]
  exact ContinuousLinearMap.ext fun y => a (Submodule.mem_top (x := y))

theorem no_symmetric_derived (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (e : raising G D = ⊥) : derived (alg G) ⊓ symmetric V = ⊥ := by
  have l : lowering G D = ⊥ := by
    apply eq_bot_iff.mpr
    intro X x
    have z := t.adj_lowering hg p x
    rw [e,Submodule.mem_bot] at z
    rw [Submodule.mem_bot,← ContinuousLinearMap.adjoint_adjoint X,z,map_zero]
  have u := t.triangular hg r
  simp only [l,e,bot_sup_eq,sup_bot_eq] at u
  apply eq_bot_iff.mpr
  intro X x
  have a := (closed_alg hg).ideal.le x.1
  have b := t.of_neutral (show X ∈ rootSpace G T 0 by rwa [u]) x.2
  have c : X ∈ centre (alg G) := by
    refine (mem_centre (closed_alg hg) (stable_alg hg p)).mpr ⟨a,?_⟩
    intro Y y
    rw [← u] at y
    rw [br_skew,(mem_neutral.mp y).2 X b,neg_zero]
  rw [Submodule.mem_bot]
  exact Submodule.disjoint_def.mp (centre_disjoint (stable_alg hg p)) X c x.1

theorem weight_nonzero (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (hi : Adapted.Irreducible G) (u : Highest G D μ)
    (d : derived (alg G) ⊓ symmetric V ≠ ⊥) :
    ∃ H : T, H.val ∈ derived (alg G) ∧ μ H ≠ 0 := by
  by_contra! h
  exact d (no_symmetric_derived t hg p r
    (raising_trivial t hg p r hi u (invariant_highest t hg p r u h)))

end QINilpotent.PaperII.Orbit
