import Rule30.QuickStopCadenceMemoryTable

/-! Every nonterminal instruction restores a reusable register immediately. The terminal branch is followed by a unique clock break at tick 43. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Memory

variable {x : Row} {b d : Bool} {c : Command}

theorem west (a : Neutral x) (c : Command) : Primed (result c x) := by
  have h (i : Int) (e : i≤20) : result c x i=run x 11 i := by
    change step (write c (run x 10)) i=step (run x 10) i
    rw [step,step,write,write,write,
      if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have p : Primed (run x 11) := (a.returned 1).primed
  refine ⟨fun i => (h _ (by omega)).trans (p.1 i),?_⟩
  rw [←p.2]
  apply Twenty.equal_mod
  intro i l
  rw [low_bit _ (by omega),low_bit _ (by omega),move,move,h _ (by omega)]

theorem continueFrame (a : Loop x b) (e : select c b=some d) :
    Loop (result c x) d := by
  have v := output x c a.1
  have h := tested a c
  rw [e,judges] at h
  obtain ⟨u,r⟩ := of_decide_eq_true h
  refine ⟨?_,(v.read (by decide)).trans r⟩
  apply Classical.byContradiction
  intro m
  apply u
  intro i f
  exact m ((west a.1 c).neutral (i:=i) v f)

theorem tripFrame (a : Loop x b) (e : select c b=none) :
    let y := result c x
    (∀ s<32,run y s 3=idle s) ∧ (∀ s,reports y s ↔ s=32) ∧
      ∀ s,32≤s → ∃ j,j<34 ∧ run y (s+j) 3≠run y (s+j+11) 3 := by
  have h := tested a c
  rw [e,judges] at h
  have m : delay (result c x)=2 := by
    rw [delay,(output x c a.1).read (by decide)]
    exact of_decide_eq_true h
  have k : choice (result c x) 0=2 := m
  have s : First (issued (result c x)) 0 := by
    refine ⟨?_,fun _ l => by omega⟩
    rw [issued,k]
    decide
  have v := (west a.1 c).break_at s
  rw [arrival,k] at v
  exact v

end Rule30.Quick.Stop.Free.Port.Cadence.Memory
