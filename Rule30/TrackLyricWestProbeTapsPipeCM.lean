import Rule30.TrackLyricWestProbeTapsVisits

/-! Full eight-phase compilers with a finite controller and local
storage on two unbounded auxiliary lines. Only the first capture
needs external initialization. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1750000
set_option maxRecDepth 1700

def event {p : CTS.Program} (b : Ferry.Chain) (d : Line p) (f : Nat → Pair) (T : Nat) :=
  ∃N,found p f N ∧ ring b d f N T
def accepts {p : CTS.Program} (b : Ferry.Chain) (d : Line p) (x : Row) :=
  ∃T,event b d (Probe.signal x) T

variable {b : Ferry.Chain} {P v : Word} {T : Nat}

private theorem collision {p : CTS.Program} {f : Nat → Pair} {N u : Nat}
    {d : Line p} {a : Drive p} {v : Ferry.Chain}
    (h : process b d f N T=.off) (l : T≤u) (e : process b d f N u=.wait v a) : False := by
  rw [held h l] at e
  contradiction

theorem heard {d : Line (table P)} (e : event b d (trace (table P) (true::v)) T) :
    Halts CTS.next CTS.halted (CTS.initial (table P) (true::v)) := by
  obtain ⟨N,g,_,_,h⟩ := e
  obtain rfl := (Probe.learned ..).mp g
  apply Classical.byContradiction
  intro z
  obtain ⟨t,o⟩ := Contact.opens (p:=table P) (w:=true::v) (n:=T+1) (fun q => z ⟨_,q⟩)
  obtain ⟨_,_,u⟩ := commanded b d o (Nat.succ_pos _)
  have a : T≤date (table P) (true::v) (T+1) t := by
    have := o.long
    unfold date
    omega
  exact collision h a u

theorem genuine (b : Ferry.Chain) (P : Word) (d : Line (table P)) (v : Word) (T : Nat) :
    let p := table P
    let w := true::v
    event b d (trace p w) T ↔
      ∃k t,0<k ∧ opening p w k t ∧ line p w k=[] ∧
        T=date p w k t+lag (interval p w.length k) := by
  constructor
  · intro e
    obtain ⟨j,g⟩ := heard e
    obtain ⟨k,t,o,h⟩ := Empty.last (p:=table P) (w:=true::v) (k:=j) g
    obtain ⟨N,a,m⟩ := e
    obtain rfl := (Probe.learned ..).mp a
    have i : 0<k := Empty.beforeEnd (j:=0) (by change true::v≠[];simp) h
    exact ⟨k,t,i,o,h,once m (lastVisit b d o h)⟩
  rintro ⟨k,t,_,o,h,rfl⟩
  exact ⟨_,(Probe.learned ..).mpr rfl,lastVisit b d o h⟩

theorem unchanged (b : Ferry.Chain) (P : Word) (d : Line (table P)) (v : Word) (T : Nat) :
    let p := table P
    let w := true::v
    event b d (trace p w) T ↔ Ferry.event b p (trace p w) T :=
  (genuine b P d v T).trans (Ferry.genuine b P v T).symm

theorem equivalent (b : Ferry.Chain) (P : Word) (d : Line (table P)) (w : Word)
    (a : ∃v,w=true::v) :
    let p := table P
    accepts b d ((Queue.code p).row w) ↔ Ferry.accepts b p ((Queue.code p).row w) := by
  obtain ⟨v,rfl⟩ := a
  exact exists_congr (unchanged b P d v)

theorem fixed (b : Ferry.Chain) (d : Line Fixed.source) (p : Two.CM.Table) (s : Two.CM.State) :
    let w := Fixed.input (Two.CM.program p) (Two.CM.start p s)
    accepts b d (Fixed.encoding.row w) ↔ Two.CM.Terminates p s :=
  (equivalent b Fixed.P d _
    (Clock.firstBit (Weave.Counter.Small.symbols Universal.size)
      (Weave.Counter.Small.machine Universal.program)
      (Weave.Counter.Small.input
        (Fixed.start (Universal.number (Two.CM.program p) (Two.CM.start p s)))))).trans
      (Ferry.fixed _ p s)

theorem twin (b : Ferry.Chain) (d : Line Twin.Fixed.program) (p : Two.CM.Table) (s : Two.CM.State) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    accepts b d x ↔ Two.CM.Terminates p s :=
  (equivalent b Twin.Fixed.P d _
    (Clock.firstBit (Twin.symbols Universal.size) (Twin.controller Universal.program)
      (Twin.compact (Universal.initial (Two.CM.program p) (Two.CM.start p s))))).trans
      (Ferry.twin _ p s)

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
