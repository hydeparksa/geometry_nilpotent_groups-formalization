module

public import QINilpotent.PaperII.Detection.Annihilator

/-! The orthogonal complement of the kernel is perfect. It acts
faithfully on the orbit span and has zero common kernel on the horizontal
space by irreducibility for the full group. -/
@[expose] public section
namespace QINilpotent.PaperII.Detection
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {ρ : Rep G W} {v w : W} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ}
    {u z : W}
    {ℓ : Dual ℝ W} {L : Submodule ℝ W} {S : W →L[ℝ] W}

theorem perfect_perp {U : Submodule ℝ (V →L[ℝ] V)}
    (c : BracketClosed T) (s : Stable T) (m : derived T = T) (i : IdealIn U T)
    (u : Stable U) : derived (perp T U) = perp T U := by
  have t := (i.perp_ideal c).closed
  have b := s.perp_stable u
  have z : centre (perp T U) = ⊥ := by
    apply eq_bot_iff.mpr
    intro X h
    obtain ⟨x,q⟩ := (mem_centre t b).mp h
    have d : X ∈ centre T := by
      apply (mem_centre c s).mpr
      refine ⟨x.1,fun Y y => ?_⟩
      rw [← u.sum i.le] at y
      obtain ⟨Z,a,B,l,rfl⟩ := Submodule.mem_sup.mp y
      rw [map_add,br_skew X Z,i.comm u c a x,neg_zero,q _ l,zero_add]
    rw [Submodule.mem_bot]
    exact Submodule.disjoint_def.mp (centre_disjoint s) _ d (m.symm ▸ x.1)
  simpa only [z,bot_sup_eq] using centre_sum t b

noncomputable def factor (ρ : Rep G W) (v : W) :=
  perp (derived (alg G)) (annihilator ρ (orbitSpan ρ v))

theorem factor_le (ρ : Rep G W) (v : W) (hg : ClosedGroup G) : factor ρ v ≤ alg G :=
  (perp_le _ _).trans (closed_alg hg).ideal.le

theorem Witness.factor_perfect (h : Witness ρ H v ℓ) (hg : ClosedGroup G) (p : PolarGroup G) :
    derived (factor ρ v) = factor ρ v :=
  perfect_perp (closed_alg hg).ideal.closed (stable_alg hg p).derived_stable
    (perfect (closed_alg hg) (stable_alg hg p)) (annihilator_ideal hg h.invariant)
      (annihilator_stable hg p h.invariant)

theorem Witness.factor_conj (h : Witness ρ H v ℓ) (hg : ClosedGroup G) :
    ConjugationStable G (factor ρ v) :=
  (derived_stable hg).perp_stable (annihilator_conj hg h.invariant)

theorem Witness.factor_ne (h : Witness ρ H v ℓ) (hg : ClosedGroup G) (p : PolarGroup G) :
    factor ρ v ≠ ⊥ := by
  intro b
  obtain ⟨X,x,n⟩ := h.moved
  have e := (annihilator_stable hg p h.invariant).sum (annihilator_le ρ (orbitSpan ρ v))
  rw [← e,show perp _ _ = ⊥ from b,sup_bot_eq] at x
  exact n (x.2 v (mem_orbitSpan ρ v))

theorem Witness.faithful (h : Witness ρ H v ℓ) (hg : ClosedGroup G) (p : PolarGroup G)
    (x : X ∈ factor ρ v) (z : ∀ w ∈ compactOrbit ρ G v, ρ.d X w = 0) : X = 0 := by
  apply Submodule.disjoint_def.mp ((annihilator_stable hg p h.invariant).disjoint (derived (alg G))) _ _ x
  exact ⟨x.1,fun _ m => kills_span z m⟩

theorem common_kernel (hi : Adapted.Irreducible G) (n : T ≠ ⊥) (s : ConjugationStable G T)
    {x : V} (h : ∀ X ∈ T, X x = 0) : x = 0 := by
  by_contra e
  obtain ⟨X,m,u⟩ := T.ne_bot_iff.mp n
  have t : X.ker = ⊤ := by
    apply full_span hi e
    rintro _ ⟨a,ma,rfl⟩
    have k := h _ (s (mem_operators.mpr (G.inv_mem ma)) (mem_operators.mpr ma)
      (inv_op a) (op_inv a) m)
    have z := congrArg (operator a) k
    rw [map_zero] at z
    change (operator a * (operator a⁻¹ * X * operator a)) x = _ at z
    rw [← mul_assoc,← mul_assoc,op_inv,one_mul] at z
    exact z
  exact u (ContinuousLinearMap.ext fun y => show y ∈ X.ker by rw [t]; trivial)

end QINilpotent.PaperII.Detection
