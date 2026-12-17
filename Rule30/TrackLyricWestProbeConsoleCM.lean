import Rule30.TrackLyricWestProbeCarry

/-! One external nearest-neighbor bank may be reused indefinitely,
with arbitrary initial contents. Its port reports exactly the same
physical dates as the round specification on both full compilers. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 1500

def event (b : Bank) (p : CTS.Program) (f : Nat → Pair) (T : Nat) :=
  ∃N,found p f N ∧ ring p f b N T
def accepts (b : Bank) (p : CTS.Program) (x : Row) :=
  ∃T,event b p (Probe.signal x) T

variable {b : Bank} {P v : Word} {T : Nat}

theorem heard (e : event b (table P) (trace (table P) (true::v)) T) :
    Halts CTS.next CTS.halted (CTS.initial (table P) (true::v)) := by
  obtain ⟨N,g,_,_,h⟩ := e
  obtain rfl := (learned ..).mp g
  apply Classical.byContradiction
  intro z
  obtain ⟨t,o⟩ := Contact.opens (p:=table P) (w:=true::v) (n:=T+1) (fun q => z ⟨_,q⟩)
  have y := (previous (commanded b o (Nat.succ_pos _)) (duration ..)).2
  have l := o.long
  apply y
  apply later h
  unfold date
  omega

theorem genuine (b : Bank) (P v : Word) (T : Nat) :
    let p := table P
    let w := true::v
    event b p (trace p w) T ↔
      ∃k t,0<k ∧ opening p w k t ∧ line p w k=[] ∧
        T=date p w k t+lag (interval p w.length k) := by
  constructor
  · intro e
    obtain ⟨j,g⟩ := heard e
    obtain ⟨k,t,o,h⟩ := Empty.last (p:=table P) (w:=true::v) (k:=j) g
    obtain ⟨N,a,m⟩ := e
    obtain rfl := (learned ..).mp a
    have i : 0<k := Empty.beforeEnd (j:=0) (by change true::v≠[];simp) h
    exact ⟨k,t,i,o,h,once m (lastVisit b o h)⟩
  rintro ⟨k,t,_,o,h,rfl⟩
  exact ⟨_,(learned ..).mpr rfl,lastVisit b o h⟩

theorem equivalent (b : Bank) (P w : Word) (a : ∃v,w=true::v) :
    let p := table P
    accepts b p ((Queue.code p).row w) ↔ Relay.accepts p ((Queue.code p).row w) := by
  obtain ⟨v,rfl⟩ := a
  exact exists_congr fun T =>
    (genuine b P v T).trans (Relay.genuine P v T).symm

theorem fixed (b : Bank) (p : Two.CM.Table) (s : Two.CM.State) :
    let w := Fixed.input (Two.CM.program p) (Two.CM.start p s)
    accepts b Fixed.source (Fixed.encoding.row w) ↔ Two.CM.Terminates p s :=
  (equivalent b Fixed.P _
    (Clock.firstBit (Weave.Counter.Small.symbols Universal.size)
      (Weave.Counter.Small.machine Universal.program)
      (Weave.Counter.Small.input
        (Fixed.start (Universal.number (Two.CM.program p) (Two.CM.start p s)))))).trans (Relay.fixed p s)

theorem twin (b : Bank) (p : Two.CM.Table) (s : Two.CM.State) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    accepts b Twin.Fixed.program x ↔ Two.CM.Terminates p s :=
  (equivalent b Twin.Fixed.P _
    (Clock.firstBit (Twin.symbols Universal.size) (Twin.controller Universal.program)
      (Twin.compact (Universal.initial (Two.CM.program p) (Two.CM.start p s))))).trans (Relay.twin p s)

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid
