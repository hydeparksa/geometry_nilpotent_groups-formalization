module

public import QINilpotent.PaperI.BoxSymbol.Rows

/-! The augmented system has injective symbol at each non-zero complex character. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {I J K : Type*} (b : FiniteType.Frame I J K V Z)
namespace BoxSystem
variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]

theorem injective : injectiveSymbols (rows f b) := by
  intro c hc a ha
  let ξ := b.v.constr ℝ c
  have axes (i : I) : ξ (b.v i) = c i := Basis.constr_basis _ _ _ _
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
  have sol : BoxSystem f (b.make a) Y := by
    rw [rows_iff f b]
    unfold FiniteType.Frame.act
    rw [eq,b.read_make]
    exact ha
  obtain ⟨u,w,z⟩ := vanish (ξ := ξ) sol ne
  rw [← b.read_make a]
  funext k
  rcases k with i|⟨i,j⟩|j <;> simp [FiniteType.Frame.read,u,w,z]

end BoxSystem

end QINilpotent.PaperI.Geometry
