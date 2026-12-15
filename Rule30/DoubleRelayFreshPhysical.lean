import Rule30.DoubleRelayFreshCycle

/-!
The two retained symbols are simultaneously visible at −301 and
−304 in each restored packet. The second restored packet reverses
their order. This gives the same one-site intervention for either.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh
open Two.Feedback
open Serial (writeTime seenTime returnTime)

abbrev script (s : Supply) := Flow.board (command s)
abbrev Gate (s : Supply) := Flow.Gate (command s)
def input (s : Supply) (z : Bits) := Flow.install (command s) (pack z)
def pins (x : Row) : Bits := (x (-301),x (-304))
def panel (x : Row) (n : Nat) := pins (run x (writeTime n))

def parse : Word → State
  | a::_::b::_ => pack (a,b)
  | _ => 0
def encoder (s : Supply) :=
  Stream.compile (script s) (1+turns s.later) (turns s.later) parse

theorem repeats (s : Supply) :
    Stream.Repeats (script s) (1+turns s.later) (turns s.later) := by
  refine ⟨positive _,?_⟩
  rintro (_|i) h
  · omega
  rw [show i+1+turns s.later=i+turns s.later+1 by omega]
  simp only [script,Flow.board,fixed s i (by omega)]

theorem encoded (s : Supply) (z : Bits) :
    (encoder s).row (start s.initial z)=input s z := by
  rw [encoder,(repeats _).built];rfl

theorem bound (s : Supply) (z : Bits) :
    let t := 6566*(1+turns s.later+turns s.later)
    ((encoder s).data (start s.initial z)).length+(encoder s).left.bits.length≤
      2+t+44+2^(2*t) := by
  have h := Stream.budget (script s) (1+turns s.later) (turns s.later)
    parse (start s.initial z)
  dsimp only at h
  rw [(Flow.cost _).clock] at h
  exact h

theorem initialCommon (s : Supply) (y z : Bits) (j : Int) (l : j< -2 ∨ 31<j) :
    input s y j=input s z j :=
  Stream.exterior _ _ _ j (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem path (s : Supply) (z : Bits) :
    Flow.Path (command s) 0 (run (input s z) 663) (result s z) := by
  apply Flow.Gate.path
  · rw [firstCode];exact Flow.start _ _
  intro n;rw [Nat.zero_add,recurrence]

theorem written (s : Supply) (z : Bits) (n : Nat) :
    Gate s n (run (input s z) (writeTime n)) (result s z n) :=
  (path s z).received n

theorem twoPins {f : Flow.Commands} {n : Nat} {x : Row} {z : Bits}
    (h : Flow.Gate f n x (pack z)) : pins x=z := by
  have e : ∀ a b : Bool, (Five.packet (encode (pack (a,b)))).testBit 4=b := by decide +kernel
  apply Prod.ext
  · exact h.raw.trans (high _)
  exact (h.data 4 (by decide)).symm.trans (e z.1 z.2)

theorem pairAt {s : Supply} {z y : Bits} {n : Nat}
    (h : result s z n=pack y) : panel (input s z) n=y := by
  have v := written s z n
  rw [h] at v
  exact twoPins v

theorem received (s : Supply) (z : Bits) (n : Nat) :
    Pent.read (run (input s z) (returnTime n))=result s z n := by
  rw [show returnTime n=writeTime n+5903 by unfold returnTime writeTime;omega,run_add]
  exact (written s z n).arrival.2.readout

theorem common (s : Supply) (y z : Bits) (n : Nat) (j : Int) (l : j< -2) :
    run (input s y) (returnTime n) j=run (input s z) (returnTime n) j := by
  rw [show returnTime n=writeTime n+5903 by unfold returnTime writeTime;omega,run_add,run_add]
  exact (written s y n).common (written s z n) _ l

theorem events (s : Supply) (z : Bits) (q : State) (t : Nat) :
    (alarm q).fires (run (input s z) t) ↔ ∃ n,t=seenTime n ∧ result s z n=q :=
  (path s z).detect _ _

theorem detect (s : Supply) (z : Bits) (t : Nat) :
    signal.fires (run (input s z) t) ↔
      ∃ k i,i<6 ∧ t=seenTime (marker s k i) ∧ spin z k=target i := by
  rw [signal,events]
  constructor
  · rintro ⟨n,e,v⟩
    obtain ⟨k,i,l,rfl,a⟩ := (occurrence s z n).mp v
    exact ⟨k,i,l,e,a⟩
  rintro ⟨k,i,l,e,a⟩
  exact ⟨_,e,(occurrence _ _ _).mpr ⟨k,i,l,rfl,a⟩⟩

theorem fifo (s : Supply) (z : Bits) (k i : Nat) (u : i<(payload (spin z k)).length) :
    signal.fires (run (input s z) (seenTime (marker s k i))) ↔ (payload (spin z k))[i]=true := by
  have g := (written s z (marker s k i)).seen
  rw [←run_add,show writeTime (marker s k i)+455=seenTime (marker s k i) by
    unfold writeTime seenTime;omega,atMarker _ _ _ _ (Nat.lt_of_lt_of_le u (size _))] at g
  rw [signal,sent _ _ u,←pulse i (spin z k)]
  exact g.read

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh
