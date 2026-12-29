module

public import QINilpotent.PaperII.Orbit.Conclusion
public import QINilpotent.PaperII.Retract.Exposed

/-! To bound a cyclic summand from above it is enough to
check its generating weight and stability under lowering. Commute
an arbitrary operator past one lowering at a time. -/
@[expose] public section
namespace QINilpotent.PaperII.Span
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Retract
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F W : Submodule ℝ V} {H Z : T} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}

theorem algebra_preserves (hg : ClosedGroup G) (E : Submodule ℝ V) :
    alg G ≤ preserving (cyclic G E) := by
  intro X hx
  exact deriv_mem (flow_deriv_zero X)
    (.of_forall fun s => cyclic_preserved (hg.line_principal hx s) E)

def descendants (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (E : Submodule ℝ V) :=
  sInf {F | E ≤ F ∧ lowering G D ≤ preserving F}

theorem desc_le (a : E ≤ F) (b : lowering G D ≤ preserving F) : descendants G D E ≤ F :=
  sInf_le (show F ∈ {F | E ≤ F ∧ lowering G D ≤ preserving F} from ⟨a,b⟩)

theorem le_desc (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (E : Submodule ℝ V) :
    E ≤ descendants G D E := le_sInf fun _ h => h.1

theorem lower_desc (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (E : Submodule ℝ V) :
    lowering G D ≤ preserving (descendants G D E) := by
  intro X h x hx
  apply Submodule.mem_sInf.mpr
  intro F hF
  exact hF.2 h _ (sInf_le hF hx)

theorem desc_stable (t : Torus G T) (hg : ClosedGroup G) (r : Regular G D) (u : Highest G D μ) :
    alg G ≤ preserving (descendants G D (hSpace T μ)) := by
  let W := descendants G D (hSpace T μ)
  let F := W ⊓ ⨅ X : alg G, W.comap X.val.toLinearMap
  have start : hSpace T μ ≤ F := by
    refine le_inf (le_desc _ _ _) (le_iInf fun X => ?_)
    obtain ⟨A,hA,B,hB,e⟩ := Submodule.mem_sup.mp ((t.triangular hg r).ge X.property)
    obtain ⟨C,hC,N,hN,rfl⟩ := Submodule.mem_sup.mp hA
    intro x hx
    change X.val x ∈ W
    rw [← e]
    change C x + N x + B x ∈ W
    rw [u.kills hB hx,add_zero]
    exact W.add_mem (lower_desc _ _ _ hC _ (le_desc _ _ _ hx))
      (le_desc _ _ _ (preserves_neutral hN _ hx))
  have stable : lowering G D ≤ preserving F := by
    intro X h x hx
    refine ⟨lower_desc _ _ _ h x hx.1,(Submodule.mem_iInf _).mpr fun Y => ?_⟩
    have act (Z : V →L[ℝ] V) (z : Z ∈ alg G) : Z x ∈ W :=
      (Submodule.mem_iInf _).mp hx.2 ⟨Z,z⟩
    have d := act _ (hg.bracket Y.property (raising_le _ _ h))
    change Y.val (X x) - X (Y.val x) ∈ W at d
    change Y.val (X x) ∈ W
    exact (sub_add_cancel _ _ : Y.val (X x) - X (Y.val x) + X (Y.val x) = Y.val (X x)) ▸
      W.add_mem d (lower_desc _ _ _ h _ (act _ Y.property))
  intro X h x hx
  exact (Submodule.mem_iInf _).mp (desc_le start stable hx).2 ⟨X,h⟩

theorem lower_suffices (t : Torus G T) (hg : ClosedGroup G) (r : Regular G D) (u : Highest G D μ)
    (a : hSpace T μ ≤ F) (b : lowering G D ≤ preserving F) : cyclic G (hSpace T μ) ≤ F :=
  (cyclic_le fun _ h _ x => preserves_principal hg (desc_stable t hg r u) h _
    (le_desc _ _ _ x)).trans (desc_le a b)

end QINilpotent.PaperII.Span
