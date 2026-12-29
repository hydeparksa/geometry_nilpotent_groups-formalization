module

public import QINilpotent.PaperI.FlagRigidity.Localise

/-! For a fixed tensor, only finitely many upper spaces occur, even as the parameter and the omitted jumps vary. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ V] {t : Triple V Z}

structure Mark (t : Triple V Z) [FiniteDimensional ℝ V] where
  p : Balance t
  e : Basis (Fin (finrank ℝ V)) ℝ V
  fits : Adapted e p.b.val
  r : ℝ
  hr : r ≤ 1

namespace Mark
variable (m : Mark t)

def space : Submodule ℝ V := m.p.b.level m.r m.hr

def select : Set (Fin (finrank ℝ V)) := {i | m.r ≤ m.p.b.val (m.e i)}

noncomputable def code :=
  (m.p.forbidden m.e, m.select,
    (⟨finrank ℝ m.space,Nat.lt_succ_of_le m.space.finrank_le⟩ : Fin (finrank ℝ V + 1)))

theorem same (n : Mark t) (h : n.code = m.code) (u : (⇑n.e) ∈ m.p.columns m.e) :
    n.space = m.space := by
  have v : n.select = m.select := congrArg (fun c => c.2.1) h
  have d : finrank ℝ n.space = finrank ℝ m.space := congrArg (fun c => c.2.2.val) h
  apply Submodule.eq_of_le_of_finrank_eq _ d
  rw [space,n.p.b.level_span n.fits]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,a,rfl⟩
  have b : i ∈ m.select := v ▸ (show i ∈ n.select from a)
  exact le_trans b (u i)

theorem finite_spaces : (Set.range (space (t := t))).Finite := by
  apply finite_separated code (fun m => ⇑m.e)
  intro m
  obtain ⟨f,p,n,g⟩ := m.p.localise m.fits
  refine ⟨f,p,n,fun q h u => m.same q h (g _ u ?_)⟩
  intro i j k w
  have a : q.p.forbidden q.e = m.p.forbidden m.e := congrArg Prod.fst h
  rw [← a] at w
  exact q.p.above w

end Mark

def possible (t : Triple V Z) : Set (Submodule ℝ V) :=
  {S | ∃ (p : Balance t) (r : ℝ) (hr : r ≤ 1), p.b.level r hr = S}

theorem finite_possible (t : Triple V Z) : (possible t).Finite := by
  apply (Mark.finite_spaces (t := t)).subset
  rintro _ ⟨p,r,hr,rfl⟩
  obtain ⟨e,he⟩ := adapted_exists p.b.finite
  exact ⟨⟨p,e,he,r,hr⟩,rfl⟩

end QINilpotent.PaperI.Flag
