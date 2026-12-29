module

public import QINilpotent.PaperII.FiniteType.ContactFrame

/-! Paper II §2, red:minimal. Test the formal rows in an arbitrary
operator module. In particular a scalar test produces precisely the
complex equations checked in the character argument. -/
@[expose] public section
namespace QINilpotent.PaperII.FiniteType
open Module

variable {ι κ σ V Z M : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] [AddCommGroup M] [Module ℝ M]
    [Module ℂ M] [IsScalarTower ℝ ℂ M]

namespace Frame

variable (b : Frame ι κ σ V Z) (X : V →ₗ[ℝ] End ℂ M) (F : Components V Z M)

noncomputable def act : Rows ι κ σ →ₗ[ℂ] M := evaluate (fun i => X (b.v i)) (b.read F)

theorem act_term (i : Index ι κ σ) : b.act X F (term [] i) = b.read F i := by
  rw [act,evaluate_term]
  rfl

theorem act_D (v : V) (r : Rows ι κ σ) :
    b.act X F (b.D v r) = X v (b.act X F r) := by
  induction v using extend_basis b.v with
  | zero => simp
  | add v a hv ha =>
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,hv,ha]
  | smul c v hv =>
    rw [map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
      LinearMap.map_smul_of_tower,hv]
  | base i =>
    rw [D,Basis.constr_basis,act,evaluate_prepend]

theorem act_u (l : Dual ℝ V) : b.act X F (b.unknowns.u l) = F.u l := by
  suffices ((b.act X F).restrictScalars ℝ).comp b.unknowns.u = F.u from
    LinearMap.congr_fun this l
  apply b.u.ext
  intro i
  rw [LinearMap.comp_apply,LinearMap.restrictScalars_apply,unknowns,make,Basis.constr_basis,
    act_term]
  rfl

theorem act_w (v : V) (l : Dual ℝ Z) : b.act X F (b.unknowns.w v l) = F.w v l := by
  suffices ((b.act X F).restrictScalars ℝ).compRight ℝ ∘ₗ b.unknowns.w = F.w from
    LinearMap.congr_fun (LinearMap.congr_fun this v) l
  apply b.v.ext
  intro i
  apply b.z.ext
  intro j
  change b.act X F (b.unknowns.w (b.v i) (b.z j)) = _
  rw [unknowns,make,Basis.constr_basis,Basis.constr_basis,act_term]
  rfl

theorem act_z (l : Dual ℝ Z) : b.act X F (b.unknowns.z l) = F.z l := by
  suffices ((b.act X F).restrictScalars ℝ).comp b.unknowns.z = F.z from
    LinearMap.congr_fun this l
  apply b.z.ext
  intro i
  rw [LinearMap.comp_apply,LinearMap.restrictScalars_apply,unknowns,make,Basis.constr_basis,
    act_term]
  rfl

theorem act_second (R : Triple V Z) (a v : V) (l : Dual ℝ Z) :
    b.act X F (b.second R a v l) = X v (F.w a l) + F.u (l.comp (R.T a v)) := by
  rw [second,map_add,act_D,act_w,act_u]

theorem act_third (a : V) (l : Dual ℝ Z) :
    b.act X F (b.third a l) = X a (F.z l) + F.w a l := by
  rw [third,map_add,act_D,act_z,act_w]

theorem solves_iff (R : Triple V Z) :
    F.solves R X ↔ ∀ r ∈ b.equations R, b.act X F r = 0 := by
  constructor
  · rintro ⟨h₂,h₃⟩ _ (⟨a,v,l,rfl⟩|⟨a,l,rfl⟩)
    · rw [act_second,h₂]
    · rw [act_third,h₃]
  · intro h
    constructor
    · intro a v l
      rw [← b.act_second]
      exact h _ (Or.inl ⟨a,v,l,rfl⟩)
    · intro a l
      rw [← b.act_third]
      exact h _ (Or.inr ⟨a,l,rfl⟩)

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]

theorem injective_symbols {R : Triple V Z} (test : noCharacters R) :
    injectiveSymbols (b.equations R) := by
  intro c hc a ha
  let ξ := b.v.constr ℝ c
  have axes (i : ι) : ξ (b.v i) = c i := Basis.constr_basis _ _ _ _
  have ne : ξ ≠ 0 := by
    intro eq
    exact hc (funext fun i => by rw [← axes,eq,LinearMap.zero_apply]; rfl)
  let Y : V →ₗ[ℝ] End ℂ ℂ := {
    toFun := scalars ξ
    map_add' := by intro x y; simp [scalars,add_smul]
    map_smul' := by intro t x; simp only [scalars,map_smul,RingHom.id_apply,smul_assoc] }
  have eq : (fun i => Y (b.v i)) = scalars c := by
    funext i
    change ξ (b.v i) • (1 : End ℂ ℂ) = _
    rw [axes]
    rfl
  have sol : (b.make a).solves R Y := by
    rw [b.solves_iff]
    unfold act
    rw [eq,b.read_make]
    exact ha
  obtain ⟨u,w,z⟩ := (b.make a).at_character test ne sol
  rw [← b.read_make a]
  funext k
  rcases k with i|⟨i,j⟩|j <;> simp [read,u,w,z]

end Frame
end QINilpotent.PaperII.FiniteType
