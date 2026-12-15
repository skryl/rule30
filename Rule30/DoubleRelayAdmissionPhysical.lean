import Rule30.DoubleRelayAdmissionRun
import Rule30.DoubleRelayPortEntry

/-!
One common finite encoding for all four choices on any older tail.
Here label zero means an emitted high payload digit. It is not an
empty-queue signal. No header, crossing or padding emits that label.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission
open Serial (writeTime seenTime returnTime symbol)

abbrev script (d : Word) := Flow.board (command d)
abbrev Gate (d : Word) := Flow.Gate (command d)
def input (d : Word) (z : Bits) := Flow.install (command d) (pack z)
def signal := alarm 0
def raw (x : Row) (n : Nat) := run x (writeTime n) (-301)

def parse : Word → State
  | a::b::_ => pack (a,b)
  | _ => 0
def encoder (d : Word) :=
  Stream.compile (script d) (1+turns d.length) (turns d.length) parse

theorem repeats (d : Word) :
    Stream.Repeats (script d) (1+turns d.length) (turns d.length) := by
  refine ⟨positive d,?_⟩
  rintro (_|i) h
  · omega
  rw [show i+1+turns d.length=i+turns d.length+1 by omega]
  simp only [script,Flow.board,fixed d i (by omega)]

theorem encoded (d : Word) (z : Bits) :
    (encoder d).row (original d z)=input d z := by
  rw [encoder,(repeats _).built];rfl

theorem bound (d : Word) (z : Bits) :
    let t := 6566*(1+turns d.length+turns d.length)
    ((encoder d).data (original d z)).length+(encoder d).left.bits.length≤2+t+44+2^(2*t) := by
  have h := Stream.budget (script d) (1+turns d.length) (turns d.length) parse (original d z)
  dsimp only at h
  rw [(Flow.cost _).clock] at h
  exact h

theorem initialCommon (d : Word) (y z : Bits) (j : Int) (l : j< -2 ∨ 31<j) :
    input d y j=input d z j :=
  Stream.exterior _ _ _ j (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem path (d : Word) (z : Bits) :
    Flow.Path (command d) 0 (run (input d z) 663) (result d z) := by
  apply Flow.Gate.path
  · rw [firstCode];exact Flow.start _ _
  intro n;rw [Nat.zero_add,recurrence]

theorem written (d : Word) (z : Bits) (n : Nat) :
    Gate d n (run (input d z) (writeTime n)) (result d z n) :=
  (path d z).received n

theorem read (d : Word) (z : Bits) (n : Nat) :
    let x := input d z
    let q := result d z n
    raw x n=symbol q ∧
    Pent.read (run x (returnTime n))=q ∧ Serial.head (run x (returnTime n))=symbol q := by
  have h := written d z n
  dsimp only
  rw [show returnTime n=writeTime n+5903 by unfold returnTime writeTime;omega,run_add]
  exact ⟨h.raw,h.arrival.2.readout,h.station⟩

theorem common (d : Word) (y z : Bits) (n : Nat) (j : Int) (l : j< -2) :
    run (input d y) (returnTime n) j=run (input d z) (returnTime n) j := by
  rw [show returnTime n=writeTime n+5903 by unfold returnTime writeTime;omega,run_add,run_add]
  exact (written d y n).common (written d z n) _ l

theorem events (d : Word) (z : Bits) (q : State) (t : Nat) :
    (alarm q).fires (run (input d z) t) ↔ ∃ n,t=seenTime n ∧ result d z n=q :=
  (path d z).detect _ _

theorem detect (d : Word) (z : Bits) (t : Nat) :
    signal.fires (run (input d z) t) ↔
      ∃ k i, i<6 ∧ t=seenTime (marker d k i) ∧ spin z k=target i := by
  rw [signal,events]
  constructor
  · rintro ⟨n,e,v⟩
    obtain ⟨k,i,l,rfl,a⟩ := (occurrence d z n).mp v
    exact ⟨k,i,l,e,a⟩
  rintro ⟨k,i,l,e,a⟩
  exact ⟨_,e,(occurrence d z _).mpr ⟨k,i,l,rfl,a⟩⟩

theorem fifo (d : Word) (z : Bits) (k i : Nat) (u : i<(payload (spin z k)).length) :
    signal.fires (run (input d z) (seenTime (marker d k i))) ↔ (payload (spin z k))[i]=true := by
  have g := (written d z (marker d k i)).seen
  rw [←run_add,show writeTime (marker d k i)+455=seenTime (marker d k i) by
    unfold writeTime seenTime;omega,atMarker _ _ _ _ (Nat.lt_of_lt_of_le u (size _))] at g
  rw [signal,sent _ _ u,←pulse i (spin z k)]
  exact g.read

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission
