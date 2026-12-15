import Rule30.DoubleRelayAlternateSource
import Rule30.DoubleRelayPortFlow

/-!
All-time recognition of both heads on the two unedited orbits.
The choice recurs under a fixed finite encoding of one cycle.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate

abbrev script (d : Data) := Flow.script (step d)
abbrev input (d : Data) := Flow.input (step d)
abbrev Gate (d : Data) := Flow.Gate (step d)
abbrev Track (d : Data) (i : Nat) (x : Row) (b : Bool) :=
  Flow.Path (step d) i x (result d b)

def encoder (d : Data) :=
  Stream.compile (script d) 1 (turns d) (fun w => initialBit (w.headD false))

theorem repeats (d : Data) : Stream.Repeats (script d) 1 (turns d) := by
  refine ⟨by unfold turns;omega,?_⟩
  rintro (_|i) h
  · omega
  have e : atPhase d (i+turns d)=atPhase d i := by simp [atPhase]
  rw [show i+1+turns d=i+turns d+1 by omega]
  simp only [script,Flow.script,Flow.operation,step,e]

theorem built (d : Data) (b : Bool) : (encoder d).row [b,true]=input d b := by
  rw [encoder,(repeats _).built];rfl

theorem bound (d : Data) (b : Bool) :
    let t := 6566*(1+turns d)
    ((encoder d).data [b,true]).length+(encoder d).left.bits.length≤2+t+44+2^(2*t) := by
  have h := Stream.budget (script d) 1 (turns d)
    (fun w => initialBit (w.headD false)) [b,true]
  dsimp only at h
  rw [(Flow.regular _).clock] at h
  exact h

theorem single (d : Data) (j : Int) :
    input d false j≠input d true j ↔ j= -2 := Stream.single _ _

theorem initial (d : Data) (b : Bool) :
    result d b 0=pending b ∧ here d b 0=CTS.initial (tag d) [b,true] := by
  have e : atPhase d 0=0 := Nat.zero_mod _
  refine ⟨?_,?_⟩
  · rw [result,e];rfl
  simp only [here,queue,e]
  rfl

theorem continueFrom {d : Data} (g : Good d) {k : Nat} {b : Bool} {x : Row}
    (h : Gate d (k*turns d) x (pending b)) :
    Track d (k*turns d) x b := by
  rw [←(initial d b).1] at h
  apply Flow.Gate.path h
  intro n
  rw [step,again,←step]
  exact (advance d g b n).1

theorem track (d : Data) (g : Good d) (b : Bool) :
    Track d 0 (run (input d b) 663) b := by
  have h := Flow.loaded (step d) b
  rw [←Nat.zero_mul (turns d)] at h
  have e := continueFrom g h
  rwa [Nat.zero_mul] at e

theorem written (d : Data) (g : Good d) (b : Bool) (n : Nat) :
    Gate d n (run (input d b) (writeTime n)) (result d b n) :=
  (track d g b).written n

theorem commonLower (d : Data) (g : Good d) (n : Nat) (j : Int) (l : j< -2) :
    run (input d false) (returnTime n) j=run (input d true) (returnTime n) j := by
  rw [show returnTime n=writeTime n+5903 by unfold returnTime writeTime;omega,run_add,run_add]
  exact (written d g false n).common (written d g true n) _ l

theorem events (d : Data) (g : Good d) (b : Bool) (q : State) (t : Nat) :
    (alarm q).fires (run (input d b) t) ↔ ∃ n, t=seenTime n ∧ result d b n=q :=
  (track d g b).absolute _ _

theorem quiet (d : Data) (g : Good d) (b : Bool) (t : Nat) :
    ¬emptyAlarm.fires (run (input d b) t) := by
  rw [emptyAlarm,events d g]
  exact fun ⟨n,_,v⟩ => (alive _ _ _).1 v

theorem heads (d : Data) (g : Good d) (b c : Bool) (t : Nat) :
    reports c (run (input d b) t) ↔ ∃ n, t=seenTime n ∧ (queue d b n).head?=some c := by
  constructor
  · rintro ⟨q,_,e,f⟩
    obtain ⟨n,u,rfl⟩ := (events d g _ _ _).mp f
    exact ⟨n,u,by rw [(alive _ _ _).2,e]⟩
  rintro ⟨n,u,v⟩
  rw [(alive _ _ _).2] at v
  exact ⟨_,(alive d b n).1,Option.some.inj v,(events d g _ _ _).mpr ⟨n,u,rfl⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate
