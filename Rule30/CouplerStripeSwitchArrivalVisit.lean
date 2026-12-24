import Rule30.CouplerStripeSwitchArrivalRound
import Rule30.CouplerStripeSwitchArrivalSensor

/-! An occupied slot guarantees a first hit. From the event
time itself the answer is always one tick away at a fixed site. -/
namespace Rule30.WriteChain.Switch.Arrival
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Triple (code evaluate A B)

variable {a : Program} {n t : Nat} {m : Input} {d : Bool}

theorem earliest (a : Program) {n : Nat} (e : a n≠none) :
    ∃i m d,Leading a i m d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃j,j<n ∧ a j≠none
    · obtain ⟨j,l,v⟩ := h
      exact ih j l v
    cases y : a n with
    | none => contradiction
    | some u =>
      obtain ⟨m,d⟩ := u
      exact ⟨n,m,d,fun j l => Classical.byContradiction (fun z => h ⟨j,l,z⟩),y⟩

theorem silence (a : Program) : (¬∃t,hit (sheet a) t) ↔ ∀i,a i=none := by
  constructor
  · intro b i
    apply Classical.byContradiction
    intro e
    obtain ⟨j,m,d,h⟩ := earliest a e
    exact b ⟨_,h.alarm.1.1⟩
  intro b
  rw [empty b]
  rintro ⟨t,e⟩
  exact absent t e

theorem unique {x : Row} {u : Nat} (h : first x t) (g : first x u) : t=u := by
  rcases Nat.lt_trichotomy t u with z|z|z
  · exact False.elim (g.2 t z h.1)
  · exact z
  exact False.elim (h.2 u z g.1)

theorem Leading.visit (h : Leading a n m d) (z : first (sheet a) t) :
    (Rule30.run (sheet a) t (-323),Rule30.run (sheet a) t (-322))=code m ∧
    Rule30.run (sheet a) t (-321)=operand m d ∧
    Rule30.run (sheet a) (t+1) (-322)=evaluate (code m) (operand m d) ∧
    Rule30.run (sheet a) (t+2) (-321)=(!(A m || B m)) := by
  rw [unique z h.alarm.1]
  have c := h.station.1
  exact ⟨c.command,c.old,c.answer,c.result⟩

theorem contact (z : first (sheet a) t) :
    ∃n m d,Leading a n m d ∧ read (sheet a) t=literal (code m) d ∧
      Round (sheet a) t (-321) m d := by
  have v : ∃n,a n≠none := by
    apply Classical.byContradiction
    intro b
    apply (silence a).mpr _ ⟨_,z.1⟩
    intro n
    exact Classical.byContradiction (fun e => b ⟨n,e⟩)
  obtain ⟨_,v⟩ := v
  obtain ⟨i,m,d,h⟩ := earliest a v
  rw [unique z h.alarm.1]
  exact ⟨i,m,d,h,h.alarm.2,h.station⟩

end Rule30.WriteChain.Switch.Arrival
