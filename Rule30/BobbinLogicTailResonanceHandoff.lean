import Rule30.BobbinLogicTailResonanceMemory
import Rule30.BobbinLogicReturnRotate

/-! Both labels return the exact same layout before a second
invocation. Each can insert its own increment and issue its own
next selector. The new counter value is computed by the source. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Memory
open Subst
open Mirror.Latch (writeState state)
open Rotate (Later)
set_option Elab.async false
set_option maxHeartbeats 700000

def entry (f : Bool → Tape) (b : Bool) (n : Nat) :=
  scan 0 (input f b n)
def header (f : Bool → Tape) (b : Bool) := Ramp.block f++Launch.cut b++start

theorem layout (f : Bool → Tape) (b : Bool) (n : Nat) :
    entry f b n=⟨4,header f b++data n++finish⟩ := by
  rw [entry,installed]
  simp only [header,wire,List.append_assoc]

def hook := writeState 1 ⟨4,finish⟩
def issue (f : Bool → Tape) (b : Bool) (d : Nat) : State :=
  ⟨1,hook++(header f b++data d)⟩

theorem advanced (s : Bool → State) (b : Bool) (n : Nat) :
    turns (entry (program s) b n) (Launch.delay b+1)=update (s b) n :=
  (Fifo.exact _ _).symm.trans (execute s b n)

theorem nonempty (f : Bool → Tape) (b : Bool) (n : Nat) : (entry f b n).ones≠[] := by
  rw [layout]
  have z : finish≠[] := by decide +kernel
  simp [z]

theorem handoff (f : Bool → Bool → Tape) (b : Bool) (e : Bool → Bool)
    (d : Bool → Nat) (n : Nat) :
    Later (entry (program (fun i => issue (f i) (e i) (d i))) b n)
      (entry (f b) (e b) (d b+n)) := by
  let s := fun i => issue (f i) (e i) (d i)
  have a : turns (entry (program s) b n) (Launch.delay b+1)=
      ⟨1,hook++(header (f b) (e b)++data (d b+n))⟩ := by
    rw [advanced]
    change State.mk 1 ((hook++(header (f b) (e b)++data (d b)))++data n)=_
    rw [List.append_assoc,List.append_assoc,data,data,data,Action.rep.add]
  rw [layout (f b)]
  exact Rotate.after (nonempty (program s) b n) (Nat.succ_pos _) a
    (state 1 ⟨4,finish⟩)

theorem second (f : Bool → Bool → Tape) (b : Bool) (e : Bool → Bool)
    (d : Bool → Nat) (n : Nat) :
    Later (entry (program (fun i => issue (f i) (e i) (d i))) b n)
      (result (f b) (e b) (d b+n)) := by
  apply (handoff f b e d n).trans
  intro w t h
  obtain ⟨u,a,g⟩ := Rotate.strict h (nonempty _ _ _)
    (show 0<Launch.delay (e b) by unfold Launch.delay;omega)
  exact ⟨u,a,g.trans (run _ _ _)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Memory
