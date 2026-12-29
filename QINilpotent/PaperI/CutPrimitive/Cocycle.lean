module

public import QINilpotent.PaperI.CutPrimitive.Sylvester

/-! A twisted field is recorded by its scalar evaluations on the dual representation. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology
open scoped RealInnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
namespace Twist
variable (S : Action G E) (ρ : G →* Module.End ℝ V)

def Unipotent := ∀ g, IsNilpotent (ρ g - 1)

def tr (g : G) : Module.End ℝ (V →ₗ[ℝ] E) where
  toFun p := (S.T g).toLinearMap.comp (p.comp (ρ g⁻¹))
  map_add' p q := by ext v; simp
  map_smul' c p := by ext v; simp

theorem apply (g : G) (p : V →ₗ[ℝ] E) (v : V) :
    tr S ρ g p v = S.T g (p (ρ g⁻¹ v)) := rfl

theorem product (g h : G) (p : V →ₗ[ℝ] E) :
    tr S ρ (g*h) p = tr S ρ g (tr S ρ h p) := by
  ext v
  rw [apply, apply, apply, S.mul, mul_inv_rev, map_mul]
  rfl

def Cocycle (c : G → V →ₗ[ℝ] E) : Prop :=
  ∀ g h, c (g*h) = c g + tr S ρ g (c h)

def δ (p : V →ₗ[ℝ] E) (g : G) := tr S ρ g p - p

theorem exact_closed (p : V →ₗ[ℝ] E) : Cocycle S ρ (δ S ρ p) := by
  intro g h
  unfold δ
  rw [product,map_sub]
  abel

variable {S ρ} {c d : G → V →ₗ[ℝ] E}

theorem Cocycle.sub (h : Cocycle S ρ c) (k : Cocycle S ρ d) :
    Cocycle S ρ (fun g => c g - d g) := by
  intro x y
  dsimp only
  rw [h x y,k x y,map_sub]
  abel

theorem Cocycle.one (h : Cocycle S ρ c) : c 1 = 0 := by
  have hh := h 1 1
  have he : tr S ρ 1 (c 1) = c 1 := by
    ext v
    rw [apply,inv_one,S.one,map_one]
    rfl
  rw [one_mul,he] at hh
  exact (add_eq_left.mp hh.symm)

theorem Cocycle.cut (h : Cocycle S ρ c) (M : Space S) [CompleteSpace E] :
    Cocycle S ρ (fun g => M.P.toLinearMap.comp (c g)) := by
  intro x y
  ext v
  change M.P (c (x*y) v) = M.P (c x v) + S.T x (M.P (c y (ρ x⁻¹ v)))
  rw [h x y,LinearMap.add_apply,map_add,apply,M.comm]

end Twist

end QINilpotent.PaperI.Cuts
