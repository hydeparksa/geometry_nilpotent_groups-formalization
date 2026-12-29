module

public import QINilpotent.Common.Equivariance
public import Mathlib.Tactic.Ring

/-! The two horizontal tensors in Paper II §1, in the basis X,Y.
In the free algebra [X,W],[Y,W] are the coordinate vectors.
The Engel quotient retains just [X,W]. -/
@[expose] public section
namespace QINilpotent.PaperII

abbrev Plane := ℝ × ℝ

def area : Plane →ₗ[ℝ] Plane →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun y z : Plane => y.1*z.2 - y.2*z.1)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

def model {Z : Type} [AddCommGroup Z] [Module ℝ Z] (p : Plane →ₗ[ℝ] Z) :
    Triple Plane Z where
  T := {
    toFun := fun x => {
      toFun := fun y => (area y).smulRight (p x)
      map_add' := by intros; apply LinearMap.ext; intro z; simp [add_smul]
      map_smul' := by intros; apply LinearMap.ext; intro z; simp [mul_smul] }
    map_add' := by intros; apply LinearMap.ext; intro y; apply LinearMap.ext; intro z; simp [smul_add]
    map_smul' := by intro r x; apply LinearMap.ext; intro y; apply LinearMap.ext; intro z; change area y z • p (r • x) = r • area y z • p x; rw [map_smul, smul_comm] }
  skew := by
    intro x y z
    change area y z • p x = -(area z y • p x)
    have h : area y z = -area z y := by simp [area]; ring
    rw [h, neg_smul]
  cyclic := by
    intro x y z
    change area y z • p x + area z x • p y + area x y • p z = 0
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    have h : area y z • x + area z x • y + area x y • z = 0 := by
      ext <;> simp [area] <;> ring
    rw [h, map_zero]

theorem model_first {Z : Type} [AddCommGroup Z] [Module ℝ Z] (p : Plane →ₗ[ℝ] Z) :
    (model p).first = p.ker := by
  ext x
  rw [Triple.mem_first, LinearMap.mem_ker]
  constructor
  · intro h
    have e : area (1,0) (0,1) • p x = 0 := h (1,0) (0,1)
    simpa [area] using e
  · intro h y z
    change area y z • p x = 0
    rw [h, smul_zero]

def freeTensor := model (LinearMap.id : Plane →ₗ[ℝ] Plane)
def engel := model (LinearMap.fst ℝ ℝ ℝ)

theorem free_first : freeTensor.first = ⊥ := by
  rw [freeTensor, model_first]
  ext
  simp

theorem engel_first (x : Plane) : x ∈ engel.first ↔ x.1 = 0 := by
  rw [engel, model_first]
  rfl

theorem engel_common : engel.common = ⊥ := by
  apply bot_unique
  intro z hz
  have h := engel.mem_common.mp hz
  have a : area (1,0) z • (1 : ℝ) = 0 := h (1,0) (1,0)
  have b : area (0,1) z • (1 : ℝ) = 0 := h (1,0) (0,1)
  simp [area] at a b
  change z = 0
  exact Prod.ext b a

end QINilpotent.PaperII
