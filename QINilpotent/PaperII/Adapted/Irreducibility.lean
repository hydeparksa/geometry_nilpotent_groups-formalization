module

public import QINilpotent.PaperII.Adapted.Action

/-! Reduction to determinant of absolute value one. For a line
stabiliser, either an element or its inverse acts on the line by
a scalar of absolute value at most one. -/
@[expose] public section
namespace QINilpotent.PaperII.Adapted
open Module Filter Topology Set Metric
open scoped RealInnerProductSpace InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a : V ≃ₗ[ℝ] V} {ρ : Action V W} {p : W}

open Variation

def Irreducible (G : Subgroup (V ≃ₗ[ℝ] V)) :=
  ∀ U : Submodule ℝ V, (∀ a ∈ G, U.map a.toLinearMap = U) → U = ⊥ ∨ U = ⊤

def Scalars (G : Subgroup (V ≃ₗ[ℝ] V)) :=
  ∀ t : ℝ, 0 < t → ∃ a ∈ G, operator a = t • 1

def LineGroup (G : Subgroup (V ≃ₗ[ℝ] V)) (ρ : Action V W) (p : W) :=
  ∀ a : V ≃ₗ[ℝ] V, a ∈ G ↔ ρ.Line p (operator a)

theorem Scalars.normalise (hs : Scalars G) (ha : a ∈ G) :
    ∃ t : ℝ, 0 < t ∧ ∃ b ∈ G, operator b = t • operator a ∧ Unimodular (operator b) := by
  by_cases z : Subsingleton V
  · refine ⟨1,one_pos,1,G.one_mem,Subsingleton.elim _ _,one_unimodular⟩
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp z
  let t := (|(operator a).det|⁻¹) ^ (finrank ℝ V : ℝ)⁻¹
  have h := abs_pos.mpr (det_op a)
  have ht : 0 < t := Real.rpow_pos_of_pos (inv_pos.mpr h) _
  obtain ⟨d,hd,eq⟩ := hs t ht
  have op : operator (d*a) = t • operator a := by rw [op_mul,eq,smul_mul_assoc,one_mul]
  refine ⟨t,ht,d*a,G.mul_mem hd ha,op,?_⟩
  have tp : t ^ finrank ℝ V = |(operator a).det|⁻¹ :=
    Real.rpow_inv_natCast_pow (inv_pos.mpr h).le Module.finrank_pos.ne'
  rw [Unimodular,op,det_smul,abs_mul,abs_pow,abs_of_pos ht,tp,inv_mul_cancel₀ h.ne']

theorem inverse_unimodular (h : Unimodular (operator a)) : Unimodular (operator a⁻¹) := by
  have k := congrArg (fun x : V →L[ℝ] V => |x.det|) (op_inv a)
  rwa [det_mul,abs_mul,show |(operator a).det| = 1 from h,one_mul,det_one,abs_one] at k

theorem inverse_line {c : ℝ} (h : ρ.act (operator a) p = c • p) (hc : c ≠ 0) :
    ρ.act (operator a⁻¹) p = c⁻¹ • p := by
  have e := congrArg (ρ.act (operator a⁻¹)) h
  rw [← ρ.mul,inv_op,ρ.one,map_smul] at e
  exact (inv_smul_smul₀ hc _).symm.trans (congrArg (c⁻¹ • ·) e.symm)

theorem move_into {U : Submodule ℝ V} (h : U.map a.toLinearMap ≠ U) :
    ∃ x, x ∉ U ∧ operator a x ∈ U := by
  by_contra! no
  apply h
  symm
  apply Submodule.eq_of_le_of_finrank_le _ (Submodule.finrank_map_le _ _)
  intro x hx
  have m : a.symm x ∈ U := by
    by_contra z
    apply no _ z
    change a (a.symm x) ∈ U
    rwa [a.apply_symm_apply]
  exact ⟨a.symm x,m,a.apply_symm_apply _⟩

theorem move_inverse {U : Submodule ℝ V} (h : U.map a.toLinearMap ≠ U) :
    ∃ x, x ∉ U ∧ operator a⁻¹ x ∈ U := by
  by_contra! no
  apply h
  apply Submodule.eq_of_le_of_finrank_le _ (a.finrank_map_eq U).ge
  rintro _ ⟨x,hx,rfl⟩
  by_contra z
  apply no _ z
  change a.symm (a x) ∈ U
  rwa [a.symm_apply_apply]

theorem LineGroup.minimum (hl : LineGroup G ρ p) (hs : Scalars G) (hi : Irreducible G) :
    ∃ g : V ≃ₗ[ℝ] V, Unimodular (operator g) ∧ ∀ b, Unimodular b →
      ρ.cost p (operator g) ≤ ρ.cost p b := by
  have cmp (U : Submodule ℝ V) (nz : U ≠ ⊥) (nt : U ≠ ⊤) :
      ∃ A, Comparison (ρ.cost p) A ∧ ∃ x, x ∉ U ∧ A x ∈ U := by
    obtain ⟨a,ha,move⟩ : ∃ a ∈ G, U.map a.toLinearMap ≠ U := by
      by_contra! h
      exact (hi U h).elim nz nt
    obtain ⟨t,ht,b,hb,eq,ub⟩ := hs.normalise ha
    have mv : U.map b.toLinearMap ≠ U := by
      have m : b.toLinearMap = t • a.toLinearMap :=
        congrArg ContinuousLinearMap.toLinearMap eq
      rwa [m,Submodule.map_smul _ _ _ ht.ne']
    obtain ⟨c,hc⟩ := (hl b).mp hb
    by_cases h : |c| ≤ 1
    · exact ⟨_,ρ.comparison ub hc h,move_into mv⟩
    · have h' := lt_of_not_ge h
      have u : |c⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ h'.le
      exact ⟨_,ρ.comparison (inverse_unimodular ub) (inverse_line hc
        (abs_pos.mp (zero_lt_one.trans h'))) u,move_inverse mv⟩
  obtain ⟨A,u,m⟩ := Adapted.minimum (ρ.cost_cont p) cmp
  obtain ⟨g,rfl⟩ := as_operator u.ne
  exact ⟨g,u,m⟩

end QINilpotent.PaperII.Adapted
