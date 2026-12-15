import Rule30.DoubleRelayPortSlot

/-!
Each of five fixed contiguous words has an all-time law.
The same law applies after a single intervention inside a pass.
No sampling phase enters the detector.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay

def alarm (q : State) := Flash.alarm 10 q
def emptyAlarm := alarm 0
def singleWord := alarm 1

def future (a : Phase) (i : Nat) (s : State) : Nat → State
  | 0 => s
  | n+1 => action (control a (i+n)) (future a i s n)

variable {a : Phase} {i n t : Nat} {x : Row} {s q : State}

theorem events (a : Phase) (s q : State) (t : Nat) :
    (alarm q).fires (run (Stream.input (board a) s) t) ↔
      ∃ i, t=6566*i+1118 ∧ state a s (i+1)=q := Flash.live (cost a) (by decide) s q t

theorem Slot.advance (h : Slot a i x s) (n : Nat) :
    Slot a (i+n) (run x (6566*n)) (future a i s n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ,run_add,future,←Nat.add_assoc]
    exact ih.next

theorem Slot.mark (h : Slot a i x s) (n : Nat) :
    Flash.Seen 10 (run x (6566*n+455)) (future a i s n) := by
  rw [run_add]
  exact (h.advance n).seen

theorem Slot.events (h : Slot a i x s) (q : State) (t : Nat) :
    (alarm q).fires (run x t) ↔ ∃ n, t=6566*n+455 ∧ future a i s n=q := by
  constructor
  · intro g
    let n := (t+3924)/6566
    refine ⟨n,?_⟩
    exact ((h.mark n).window (by unfold n;omega) (by unfold n;omega)).mp g
  rintro ⟨n,rfl,e⟩
  exact (h.mark n).read.mpr e

theorem Slot.quiet (h : Slot a i x s) (e : s≠q) (u : t<6566) : ¬(alarm q).fires (run x t) := by
  intro g
  obtain ⟨j,eq,v⟩ := (h.events q t).mp g
  have z : j=0 := by omega
  subst j
  exact e v

theorem Ready.quiet (h : Ready a i x s) (u : t<663) : ¬(alarm q).fires (run x t) := by
  have f := h.write.seen
  rw [←run_add] at f
  exact fun g => absurd ((f.window (by omega) (by omega)).mp g).1 (by omega)

theorem Slot.empty (h : Slot a i x 0) (t : Nat) :
    emptyAlarm.fires (run x t) ↔ ∃ n,t=6566*n+455 := by
  have v (n : Nat) : future a i 0 n=0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [future,ih]
      exact (show ∀ p : Phase, action p 0=0 by decide) _
  simp only [emptyAlarm,h.events,v,and_true]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay
