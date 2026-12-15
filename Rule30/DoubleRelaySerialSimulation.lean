import Rule30.DoubleRelaySerialRun

/-!
The tag simulation starts when the input packet has been written.
The relation also holds after a later restart with the other input.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial

def Live (d : Data) (c : CTS.Config (tag d)) (x : Row) :=
  ∃ (k n : Nat) (b : Bool), c=here d b n ∧ Gate d (k*turns d+n) x (result d b n)

variable {d : Data} {i k : Nat} {x : Row} {q : State} {b : Bool} {c : CTS.Config (tag d)}

theorem Gate.quiet (h : Gate d i x q) (g : q≠0) (t : Nat) (l : t<6566) :
    ¬emptyAlarm.fires (run x t) := by
  intro f
  by_cases u : t≤455+4379
  · exact g ((h.seen.window (by omega) u).mp f).2
  have e := h.next.seen
  rw [←run_add] at e
  exact absurd ((e.window (by omega) (by omega)).mp f).1 (by omega)

theorem Live.finish (h : Live d c x) (v : CTS.halted c) : emptyAlarm.eventually x := by
  obtain ⟨k,n,b,rfl,e⟩ := h
  exact ⟨455,e.seen.read.mpr ((decoded _ _ _).1.mpr v)⟩

theorem Live.step (h : Live d c x) (v : ¬CTS.halted c) :
    ∃ t, 0<t ∧ Live d (CTS.next c) (run x t) ∧
      ∀ j<t, ¬emptyAlarm.fires (run x j) := by
  obtain ⟨k,n,b,rfl,e⟩ := h
  have u := e.next
  rw [Serial.step,again,←Serial.step,(advance d b n).1] at u
  exact ⟨6566,by decide,⟨k,n+1,b,ordinary d b n v,u⟩,
    e.quiet (fun z => v ((decoded _ _ _).1.mp z))⟩

def sim (d : Data) : Simulation (@CTS.next (tag d)) CTS.halted emptyAlarm where
  Rel := Live d
  finish := Live.finish
  advance := Live.step

theorem Gate.start (h : Gate d (k*turns d) x (pending b)) :
    (sim d).Rel (CTS.initial (tag d) [b,true]) x := by
  refine ⟨k,0,b,(initial d b).2.symm,?_⟩
  rw [(initial _ _).1];exact h

theorem correct (d : Data) (b : Bool) :
    Halts CTS.next CTS.halted (CTS.initial (tag d) [b,true]) ↔
      emptyAlarm.eventually ((encoder d).row [b,true]) := by
  have h := loaded d b
  rw [←Nat.zero_mul (turns d)] at h
  rw [built,(sim d).correct h.start]
  constructor
  · rintro ⟨n,g⟩
    exact ⟨663+n,by rwa [run_add]⟩
  rintro ⟨n,g⟩
  by_cases u : n<663
  · exact absurd g (startup d b _ u)
  exact ⟨n-663,by rwa [←run_add,show 663+(n-663)=n by omega]⟩

theorem halts (d : Data) (b : Bool) :
    Halts CTS.next CTS.halted (CTS.initial (tag d) [b,true]) ↔ b=false := by
  rw [correct,built]
  constructor
  · rintro ⟨t,e⟩
    exact ((stops _ _ _).mp e).1
  intro e
  exact ⟨_,(stops _ _ _).mpr ⟨e,0,rfl⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial
