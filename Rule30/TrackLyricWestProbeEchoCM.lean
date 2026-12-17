import Rule30.TrackLyricWestProbeEchoSeries

/-! Full CM2 transfer to the delayed local signal. The auxiliary
lattice is separate from the unedited observed Rule 30 orbit. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

def event (p : CTS.Program) (f : Nat → Pair) (T : Nat) :=
  ∃N r u,found p f N ∧ Reach p f N r ∧
    test (feed f r.last r.size) r.size u=true ∧ T=r.last-r.size+u
def accepts (p : CTS.Program) (x : Row) := ∃t,event p (Probe.signal x) t

variable {P v : Word} {k t T : Nat}

theorem genuine (P v : Word) (T : Nat) :
    let p := table P
    let w := true::v
    event p (trace p w) T ↔
      ∃k t,0<k ∧ opening p w k t ∧ line p w k=[] ∧
        T=date p w k t+lag (interval p w.length k) := by
  constructor
  · rintro ⟨N,r,u,a,c,e,h⟩
    obtain rfl := (learned ..).mp a
    obtain ⟨k,t,i,o,rfl⟩ := onlyVisits c
    have l := (every o i).2.1
    obtain ⟨g,f⟩ := ((physical o i l).2.1 u).mp e
    have d := (ample o i l).1
    dsimp only [target] at h
    exact ⟨_,_,i,o,f,by omega⟩
  rintro ⟨k,t,i,o,f,rfl⟩
  have l := (every o i).2.1
  have d := (ample o i l).1
  let D := interval (table P) (true::v).length k
  refine ⟨_,_,D+lag D,(learned ..).mpr rfl,allVisits o i,?_,?_⟩
  · exact ((physical o i l).2.1 _).mpr ⟨rfl,f⟩
  dsimp only [target,D]
  omega

theorem equivalent (P w : Word) (a : ∃v,w=true::v) :
    let p := table P
    accepts p ((Queue.code p).row w) ↔ Sync.accepts p ((Queue.code p).row w) := by
  obtain ⟨v,rfl⟩ := a
  constructor
  · rintro ⟨T,e⟩
    obtain ⟨k,t,_,o,f,_⟩ := (genuine P v T).mp e
    exact ⟨_,Sync.terminal o f⟩
  rintro ⟨_,e⟩
  obtain ⟨k,t,o,f,_⟩ := actualOpening (P:=P) (v:=v) e
  have i : 0<k := Empty.beforeEnd (j:=0) (by change true::v≠[];simp) f
  exact ⟨_,(genuine P v _).mpr ⟨k,t,i,o,f,rfl⟩⟩

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) :
    let w := Fixed.input (Two.CM.program p) (Two.CM.start p s)
    accepts Fixed.source (Fixed.encoding.row w) ↔ Two.CM.Terminates p s :=
  (equivalent Fixed.P _
    (Clock.firstBit (Weave.Counter.Small.symbols Universal.size)
      (Weave.Counter.Small.machine Universal.program)
      (Weave.Counter.Small.input
        (Fixed.start (Universal.number (Two.CM.program p) (Two.CM.start p s)))))).trans (Sync.fixed p s)

theorem twin (p : Two.CM.Table) (s : Two.CM.State) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    accepts Twin.Fixed.program x ↔ Two.CM.Terminates p s :=
  (equivalent Twin.Fixed.P _
    (Clock.firstBit (Twin.symbols Universal.size) (Twin.controller Universal.program)
      (Twin.compact (Universal.initial (Two.CM.program p) (Two.CM.start p s))))).trans (Sync.twin p s)

end Rule30.TrackLyric.West.Probe.Sync.Relay
