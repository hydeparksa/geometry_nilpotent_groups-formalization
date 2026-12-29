module

public import QINilpotent.PaperII.Detection.ComplexLine

/-! The real and imaginary parts of a complex matrix of rank one
would exhibit an invariant complex line. This proves the exact rank
condition used by the differential inequality in §3. -/
@[expose] public section
namespace QINilpotent.PaperII.Detection
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {x y : V}
    {ι : Type*} [Fintype ι]

def centraliser (T : Submodule ℝ (V →L[ℝ] V)) : Submodule ℝ (V →L[ℝ] V) where
  carrier := {A | ∀ X ∈ T, A * X = X * A}
  zero_mem' := fun X _ => by rw [zero_mul,mul_zero]
  add_mem' := fun {A B} a b X x => by rw [add_mul,mul_add,a X x,b X x]
  smul_mem' := fun t A a X x => by rw [smul_mul_assoc,mul_smul_comm,a X x]

omit [FiniteDimensional ℝ V] in
theorem centraliser_one (T : Submodule ℝ (V →L[ℝ] V)) : 1 ∈ centraliser T :=
  fun _ _ => by rw [one_mul,mul_one]

noncomputable def matrices (e : Basis ι ℝ V) (T : Submodule ℝ (V →L[ℝ] V)) :=
  (centraliser T).map (Energy.entries e).toLinearMap

omit [FiniteDimensional ℝ V] [Fintype ι] in
theorem image_line (e : Basis ι ℝ V) {u ξ : ι → ℂ}
    (a : ∀ i j, e.coord i (A (e j)) = (u i * ξ j).re)
    (b : ∀ i j, e.coord i (B (e j)) = (u i * ξ j).im)
    {j : ι} (h : ξ j ≠ 0) (z : V) : onLine (A (e j)) (B (e j)) (A z) (B z) := by
  apply onLine.extend e
  intro l
  let c := ξ l / ξ j
  have eq (i) : u i * ξ l = c * (u i * ξ j) := by
    unfold c
    rw [mul_left_comm,div_mul_cancel₀ _ h]
  refine ⟨c.re,c.im,?_,?_⟩
  · apply e.ext_elem
    intro i
    change e.coord i _ = e.coord i _
    rw [map_sub,map_smul,map_smul,a,a,b,eq i,Complex.mul_re,smul_eq_mul,smul_eq_mul]
  · apply e.ext_elem
    intro i
    change e.coord i _ = e.coord i _
    rw [map_add,map_smul,map_smul,b,b,a,eq i,Complex.mul_im,smul_eq_mul,smul_eq_mul]

theorem rank_free (e : Basis ι ℝ V) (p : derived T = T)
    (zero : ∀ x : V, (∀ X ∈ T, X x = 0) → x = 0) : Projected.noRankOne (matrices e T) := by
  rintro u ξ nu nf ⟨⟨A,a,r⟩,⟨B,b,s⟩⟩
  obtain ⟨j,h⟩ := Function.ne_iff.mp nf
  have n : ξ j ≠ 0 := h
  have ar (i j) : e.coord i (A (e j)) = (u i * ξ j).re :=
    congrArg (fun x : EuclideanSpace ℝ (ι × ι) => x (i,j)) r
  have bi (i j) : e.coord i (B (e j)) = (u i * ξ j).im :=
    congrArg (fun x : EuclideanSpace ℝ (ι × ι) => x (i,j)) s
  have line (X) (x : X ∈ T) : onLine (A (e j)) (B (e j)) (X (A (e j))) (X (B (e j))) := by
    change onLine _ _ ((X*A) (e j)) ((X*B) (e j))
    rw [← a X x,← b X x]
    exact image_line e ar bi n (X (e j))
  have z (X) (x : X ∈ T) := onLine.derived_zero line (A := X) (p.symm ▸ x)
  have f := zero _ (fun X x => (z X x).1)
  have g := zero _ (fun X x => (z X x).2)
  apply nu
  funext i
  have m : u i * ξ j = 0 := Complex.ext
    (by rw [← ar,f,map_zero,Complex.zero_re]) (by rw [← bi,g,map_zero,Complex.zero_im])
  exact (mul_eq_zero.mp m).resolve_right n

theorem normal_zero (e : Basis ι ℝ V) (m : A ∈ centraliser T) :
    Energy.normalPart e (matrices e T) A = 0 := by
  rw [Energy.normalPart,ContinuousLinearMap.comp_apply,Submodule.starProjection_apply_eq_zero_iff,
    Submodule.orthogonal_orthogonal]
  exact ⟨A,m,rfl⟩

theorem normal_sub (e : Basis ι ℝ V) (T : Submodule ℝ (V →L[ℝ] V)) (A : V →L[ℝ] V) :
    Energy.normalPart e (matrices e T) (A - 1) = Energy.normalPart e (matrices e T) A := by
  rw [map_sub,normal_zero e (centraliser_one T),sub_zero]

theorem Witness.no_rank_one (e : Basis ι ℝ V) {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {ρ : Rep G W} {v : W} {ℓ : Dual ℝ W}
    (h : Witness ρ H v ℓ) (hg : ClosedGroup G) (p : PolarGroup G) (hi : Adapted.Irreducible G) :
    Projected.noRankOne (matrices e (factor ρ v)) :=
  rank_free e (h.factor_perfect hg p) (fun _ => common_kernel hi (h.factor_ne hg p) (h.factor_conj hg))

end QINilpotent.PaperII.Detection
