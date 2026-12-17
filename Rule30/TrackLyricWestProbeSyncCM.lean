import Rule30.TrackLyricWestProbeAccount

/-! Two stationary cells and an interval of fixed size for each
command number and initial size. Only the gap between the first two
high bits of the measured depth enters the positive test. -/
namespace Rule30.TrackLyric.West.Probe.Sync
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

def event (p : CTS.Program) (f : Nat → Pair) (t : Nat) :=
  ∃N,found p f N ∧ beginTime p N≤t ∧
    pulse p f (beginTime p N) (startDelay p N) (t-beginTime p N)
def accepts (p : CTS.Program) (x : Row) := ∃t,event p (signal x) t

variable {p : CTS.Program} {P v w : Word} {k t u : Nat}

theorem unique (g : event p (trace p w) t) (d : event p (trace p w) u) : t=u := by
  obtain ⟨a,m,r,h⟩ := g
  obtain ⟨b,n,s,f⟩ := d
  obtain rfl := (learned ..).mp m
  obtain rfl := (learned ..).mp n
  have := once h f
  omega

theorem triggerAt {f : Nat → Pair} {N : Nat} :
    pulse p f (beginTime p N) (startDelay p N) (t-beginTime p N) ↔
      ∃v,station p f N t=some (0,v) ∧ positiveBit (Stretch.high v)=true := by
  rw [pulse,live]
  exact localStop ..

theorem terminal (o : opening (table P) (true::v) k t) (e : line (table P) (true::v) k=[]) :
    event (table P) (trace (table P) (true::v)) (date (table P) (true::v) k t) := by
  have i : 0<k := Empty.beforeEnd (j:=0) (by change true::v≠[];simp) e
  obtain ⟨_,l,j,g⟩ := every o i
  exact ⟨_,(learned ..).mpr rfl,j,triggerAt.mpr ⟨_,g,(measurement o i l).2.2.mpr e⟩⟩

theorem heard (a : event (table P) (trace (table P) (true::v)) t) :
    Halts CTS.next CTS.halted (CTS.initial (table P) (true::v)) := by
  obtain ⟨N,e,h,b⟩ := a
  obtain rfl := (learned ..).mp e
  apply Classical.byContradiction
  intro z
  obtain ⟨u,o⟩ := Contact.opens (p:=table P) (w:=true::v) (n:=t+1) (fun g => z ⟨_,g⟩)
  obtain ⟨_,_,r,g⟩ := every o (Nat.succ_pos _)
  have l := o.long
  unfold station at g
  have d := before (by rw [g];simp) b
  unfold date at r d
  omega

theorem actualOpening (a : event (table P) (trace (table P) (true::v)) t) :
    ∃k u,opening (table P) (true::v) k u ∧ line (table P) (true::v) k=[] ∧
      t=date (table P) (true::v) k u := by
  obtain ⟨j,b⟩ := heard a
  obtain ⟨k,u,o,g⟩ := Empty.last (p:=table P) (w:=true::v) (k:=j) b
  exact ⟨k,u,o,g,unique a (terminal o g)⟩

theorem universal (P w : Word) (a : ∃v,w=true::v) :
    let p := table P
    accepts p ((Queue.code p).row w) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  obtain ⟨v,rfl⟩ := a
  constructor
  · rintro ⟨_,b⟩
    exact heard (P:=P) (v:=v) b
  rintro ⟨k,g⟩
  obtain ⟨_,t,o,b⟩ := Empty.last (p:=table P) (w:=true::v) (k:=k) g
  exact ⟨_,terminal o b⟩

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) :
    let w := Fixed.input (Two.CM.program p) (Two.CM.start p s)
    accepts Fixed.source (Fixed.encoding.row w) ↔ Two.CM.Terminates p s :=
  (universal Fixed.P _
    (Clock.firstBit (Weave.Counter.Small.symbols Universal.size)
      (Weave.Counter.Small.machine Universal.program)
      (Weave.Counter.Small.input
        (Fixed.start (Universal.number (Two.CM.program p) (Two.CM.start p s)))))).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twin (p : Two.CM.Table) (s : Two.CM.State) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    accepts Twin.Fixed.program x ↔ Two.CM.Terminates p s :=
  (universal Twin.Fixed.P _
    (Clock.firstBit (Twin.symbols Universal.size) (Twin.controller Universal.program)
      (Twin.compact (Universal.initial (Two.CM.program p) (Two.CM.start p s))))).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackLyric.West.Probe.Sync
