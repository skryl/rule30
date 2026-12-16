import Rule30.PentaPostAlarm

/-! A single column and a chronological test for the fixed universal
source. This is an unbounded external temporal decoder. It requires no
input, dimensions or command index in addition to the column stream. -/
namespace Rule30.Penta.Post
set_option Elab.async false

def alarm (q : Signal) (d : Nat) := fire Pulse.source Pulse.source Pulse.tick q d
variable (a : Two.CM.Table) (s : Two.CM.State)

def row := seed Pulse.source (Pulse.input a s)
def date (j : Nat) := appointment Pulse.source (Pulse.input a s) (Pulse.tick j)
def report (d : Nat) := alarm (trace (row a s)) d

theorem every (d : Nat) : report a s d=true ↔
    ∃j,date a s j=d ∧ Pulse.read Pulse.source a s j=true :=
  event Pulse.source Pulse.source (Pulse.input a s) Pulse.tick Pulse.tick_bound d

theorem increasing {i j : Nat} (e : i<j) : date a s i<date a s j := by
  apply rises
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|h
    · exact Pulse.tick_grows _
    exact Nat.lt_trans (ih h) (Pulse.tick_grows _)

theorem late_date (j : Nat) : j<date a s j :=
  Nat.lt_of_le_of_lt (Pulse.tick_bound _) (above _ _ _)

theorem scheduled (j : Nat) : report a s (date a s j)=Pulse.read Pulse.source a s j := by
  apply Bool.eq_iff_iff.mpr
  rw [every]
  constructor
  · rintro ⟨k,g,h⟩
    have z : j=k := by
      rcases Nat.lt_trichotomy j k with e|e|e
      · exact False.elim ((Nat.ne_of_lt (increasing a s e)) g.symm)
      · exact e
      exact False.elim ((Nat.ne_of_lt (increasing a s e)) g)
    exact z.symm ▸ h
  exact fun h => ⟨j,rfl,h⟩

theorem detects : (∃d,report a s d=true) ↔ Two.CM.Terminates a s := by
  apply Iff.trans _ (Pulse.observe Pulse.source a s)
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨j,_,k⟩ := (every a s d).mp h
    exact ⟨j,k⟩
  rintro ⟨j,k⟩
  exact ⟨_,(scheduled a s j).trans k⟩

theorem recurrent : (∀cut,∃d,cut≤d ∧ report a s d=true) ↔ Two.CM.Terminates a s := by
  constructor
  · intro h
    obtain ⟨d,_,g⟩ := h 0
    exact (detects a s).mp ⟨d,g⟩
  intro h cut
  obtain ⟨i,f⟩ := (Pulse.observe_permanent Pulse.source a s).mpr h
  have t := late_date a s (cut+i)
  exact ⟨_,Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right cut i) t),
    (scheduled a s _).trans (f _ (Nat.le_add_left i cut))⟩

theorem silent (h : ¬Two.CM.Terminates a s) (d : Nat) : report a s d=false :=
  Bool.eq_false_iff.mpr (fun e => h ((detects a s).mp ⟨d,e⟩))

theorem raw_forecast (j : Nat) :
    trace (row a s) (date a s j) = polarity (trace (row a s)) (date a s j) 0 :=
  foretold _ _ _

end Rule30.Penta.Post
