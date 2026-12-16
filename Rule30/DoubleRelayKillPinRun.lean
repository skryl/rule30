import Rule30.DoubleRelayKillPinTable

/-!
An autonomous five-state return. Only the initial station depends
on the live pair. Every next table is fixed by the older input,
the regenerated older word and the source's four-way route.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
open Serial (writeTime seenTime returnTime)
set_option Elab.async false

def command (s : Supply) (f : Renew.Route) (n : Nat) :=
  instruction (old s (n/turns s.later)) f (n%turns s.later)
def result (s : Supply) (f : Renew.Route) (z : Bits) (n : Nat) :=
  let k := n/turns s.later
  send (wire (old s k) (n%turns s.later)) (Renew.spin f z k)
def board (s : Supply) (f : Renew.Route) := Flow.board (command s f)
def input (s : Supply) (f : Renew.Route) (z : Bits) :=
  Flow.install (command s f) (send entry (some z))
def parse (d : Word) := send entry (some (unpack (Fresh.parse d)))
def encoder (s : Supply) (f : Renew.Route) :=
  Stream.compile (board s f) (1+turns s.later) (turns s.later) parse
def time (n : Nat) := 6566*n+659

variable (s : Supply) (f : Renew.Route) (z : Bits)

theorem atTime (k i : Nat) (l : i<turns s.later) :
    result s f z (index s k i)=send (wire (old s k) i) (Renew.spin f z k) := by
  rw [result,(clock _ _ _ l).1,(clock _ _ _ l).2]

theorem first : result s f z 0=send entry (some z) := by
  rw [result,Nat.zero_mod,Nat.zero_div];rfl

theorem recurrence (n : Nat) :
    command s f n (result s f z n)=result s f z (n+1) := by
  let k := n/turns s.later
  let i := n%turns s.later
  have a : i<turns s.later := Nat.mod_lt _ (positive _)
  have e : n=index s k i := (Nat.div_add_mod n _).symm
  rw [e,command,(clock _ _ _ a).1,(clock _ _ _ a).2,atTime _ _ _ _ _ a]
  by_cases u : i+1<turns s.later
  · rw [show index s k i+1=index s k (i+1) by unfold index;omega,
      atTime _ _ _ _ _ u,advancing _ _ _ (by rwa [count])]
  rw [show index s k i+1=index s (k+1) 0 by unfold index;rw [Nat.mul_succ];omega,
    atTime _ _ _ _ _ (positive _),closing _ _ _ (by rw [count];omega),
    opened,Renew.spin]

theorem fixed (n : Nat) (u : turns s.later≤n) :
    command s f (n+turns s.later)=command s f n := by
  have e := Nat.div_pos u (positive _)
  have h := Nat.div_pos (show turns s.later≤n+turns s.later by omega) (positive _)
  simp [command,old,show n/turns s.later≠0 by omega,
    show (n+turns s.later)/turns s.later≠0 by omega]

theorem repeats : Stream.Repeats (board s f) (1+turns s.later) (turns s.later) := by
  refine ⟨positive _,?_⟩
  rintro (_|i) h
  · omega
  rw [show i+1+turns s.later=i+turns s.later+1 by omega]
  simp only [board,Flow.board,fixed s f i (by omega)]

theorem encoded : (encoder s f).row (start s.initial z)=input s f z := by
  rw [encoder,(repeats _ _).built]
  have e : parse (start s.initial z)=send entry (some z) := by
    change send entry (some (unpack (pack z)))=_
    rw [unpacked]
  rw [e];rfl

theorem bound :
    let t := 6566*(1+turns s.later+turns s.later)
    ((encoder s f).data (start s.initial z)).length+(encoder s f).left.bits.length≤
      2+t+44+2^(2*t) := by
  have h := Stream.budget (board s f) (1+turns s.later) (turns s.later)
    parse (start s.initial z)
  dsimp only at h
  rw [board,(Flow.cost _).clock] at h
  exact h

theorem initialCommon (w : Bits) (j : Int) (l : j< -2 ∨ 31<j) :
    input s f z j=input s f w j :=
  Stream.exterior _ _ _ j (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem path : Flow.Path (command s f) 0 (run (input s f z) 663) (result s f z) := by
  apply Flow.Gate.path
  · rw [first];exact Flow.start _ _
  intro n;rw [Nat.zero_add,recurrence]

theorem written (n : Nat) :
    Flow.Gate (command s f) n (run (input s f z) (writeTime n)) (result s f z n) :=
  (path s f z).received n

theorem received (n : Nat) :
    Pent.read (run (input s f z) (returnTime n))=result s f z n := by
  rw [show returnTime n=writeTime n+5903 by unfold returnTime writeTime;omega,run_add]
  exact (written s f z n).arrival.2.readout

theorem measured (n : Nat) :
    run (input s f z) (time n) (-300)=decide (result s f z n≠0) ∧
      run (input s f z) (time n+2) (-301)=decide (result s f z n=2) := by
  cases n with
  | zero => rw [first];exact startRaw _ _
  | succ n =>
    have h := raw (written s f z n)
    rw [recurrence,←run_add,←run_add,
      show writeTime n+6562=time (n+1) by unfold time writeTime;omega,
      show writeTime n+6564=time (n+1)+2 by unfold time writeTime;omega] at h
    exact h

theorem events (q : State) (t : Nat) :
    (alarm q).fires (run (input s f z) t) ↔ ∃ n,t=seenTime n ∧ result s f z n=q :=
  (path s f z).detect _ _

theorem stopped (n : Nat) :
    result s f z n=0 ↔ Renew.spin f z (n/turns s.later)=none := zero _ _

theorem contact (n : Nat) :
    run (input s f z) (time n) (-300)=false ↔
      Renew.spin f z (n/turns s.later)=none := by
  rw [(measured _ _ _ _).1,decide_eq_false_iff_not]
  simpa using stopped s f z n

theorem detects :
    signal.eventually (input s f z) ↔
      Halts CTS.next CTS.halted (CTS.initial (Renew.tag s.later f) (start s.initial z)) := by
  rw [Renew.halts]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨n,_,e⟩ := (events _ _ _ 0 _).mp h
    exact ⟨_,(stopped _ _ _ _).mp e⟩
  rintro ⟨k,e⟩
  exact ⟨_,(events _ _ _ 0 _).mpr ⟨index s k 0,rfl,
    (stopped _ _ _ _).mpr (by rwa [(clock _ _ _ (positive _)).1])⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
