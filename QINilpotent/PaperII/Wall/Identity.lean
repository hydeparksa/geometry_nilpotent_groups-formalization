module

public import QINilpotent.PaperII.Wall.Sign

/-! Recover a vector by raising the evaluated root operator. This
gives the equality mult:fullsupport, also when the root space is zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Wall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit FirstRow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable {g : Generated G D μ} {o : Outside G D J H}

def Reached (G : Subgroup (V ≃ₗ[ℝ] V)) (μ ξ : T →ₗ[ℝ] ℝ) (x : V) :=
  ∀ y ∈ hSpace T (μ-ξ), ∃ Z ∈ rootSpace G T (-ξ), Z x = y

theorem Reached.eq (v : Reached G μ ξ x) (m : x ∈ hSpace T μ) :
    hSpace T (μ-ξ) = (rootSpace G T (-ξ)).map (ContinuousLinearMap.apply ℝ V x).toLinearMap := by
  apply le_antisymm
  · intro y t
    obtain ⟨Z,a,e⟩ := v y t
    exact ⟨_,a,e⟩
  rintro _ ⟨Z,a,rfl⟩
  rw [sub_eq_add_neg]
  exact root_shift a m

theorem up (c : Chamber G D) (a : X ∈ rootSpace G T (-α))
    (v : y ∈ hSpace T ν) (z : (X†) y = 0) :
    (X†) (X y) = (frob X X * ν (sharp T α)) • y := by
  have e := DFunLike.congr_fun (c.torus.root_commutator c.closed c.polar a) y
  change (X†) (X y) - X ((X†) y) = frob X X • (sharp T α).val y at e
  rwa [z,map_zero,sub_zero,mem_hSpace.mp v,smul_smul] at e

theorem returning (c : Chamber G D) (a : X ∈ rootSpace G T (-α))
    (u : Z ∈ rootSpace G T (-(α+ξ))) : br (X†) Z ∈ rootSpace G T (-ξ) := by
  have t := root_bracket c.closed (c.torus.adj_root c.closed c.polar a) u
  rwa [show - -α + -(α+ξ) = -ξ by abel] at t

theorem Witness.returned (w : Witness G D μ J x γ Y) (g : Generated G D μ)
    (m : x ∈ hSpace T μ) (a : ξ ∈ AddSubmonoid.closure J) (v : y ∈ hSpace T (μ-ξ))
    (z : Z x = Y y) :
    br (Y†) Z x = (frob Y Y * (μ-ξ) (sharp T γ)) • y := by
  change (Y†) (Z x) - Z ((Y†) x) = _
  rw [z,w.kills _ (start_le _ _ m),map_zero,sub_zero]
  exact up g.toChamber w.root v (w.kills _ (below a v))

theorem Witness.reached (w : Witness G D μ J x γ Y) (g : Generated G D μ)
    (j : J ⊆ nodes G D) (m : x ∈ hSpace T μ) (a : Full J ξ) : Reached G μ ξ x := by
  intro v t
  obtain ⟨Z,z,e⟩ := w.image _ a.mem v t
  have p := mul_pos (frob_pos w.ne) (w.strict g j a)
  refine ⟨_,Submodule.smul_mem _ (frob Y Y * (μ-ξ) (sharp T γ))⁻¹
    (returning g.toChamber w.root z),?_⟩
  change (frob Y Y * (μ-ξ) (sharp T γ))⁻¹ • br (Y†) Z x = v
  rw [w.returned g m a.mem t e,inv_smul_smul₀ p.ne']

end QINilpotent.PaperII.Wall
