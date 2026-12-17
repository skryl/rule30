import Rule30.TrackLyricWestProbeRestart

/-! A fixed pair of stationary cells, a delay and a fresh finite word
give a unique positive report exactly for terminal inputs of either
complete eight-phase installation. Time is stretched by at most a
constant times the cube root of the ordinary physical launch date. -/
namespace Rule30.TrackLyric.West.Probe.Stretch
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

theorem terminal (o : opening (table P) (true::v) k t) (e : line (table P) (true::v) k=[]) :
    event (table P) (trace (table P) (true::v)) (date (table P) (true::v) k t) := by
  have i : 0<k := Empty.beforeEnd (j:=0) (by change true::v≠[];simp) e
  obtain ⟨_,l,j,s,y,g⟩ := every o i
  have b := pos y
  refine ⟨_,(learned ..).mpr rfl,j,endAt g ?_⟩
  have m := speak o i l y (Nat.add_sub_of_le (Nat.le_of_lt b)).symm
  rw [e,List.head?_nil] at m
  rw [reply,m]
  rfl

theorem heard (a : event (table P) (trace (table P) (true::v)) t) :
    Halts CTS.next CTS.halted (CTS.initial (table P) (true::v)) := by
  obtain ⟨N,e,h,b⟩ := a
  obtain rfl := (learned ..).mp e
  apply Classical.byContradiction
  intro z
  obtain ⟨u,o⟩ := Contact.opens (p:=table P) (w:=true::v) (n:=t+1) (fun g => z ⟨_,g⟩)
  obtain ⟨_,_,r,_,_,g⟩ := every o (Nat.succ_pos _)
  have l := o.long
  unfold station at g
  have d := earlier (by rw [g];simp) b
  unfold date stamp at r d
  omega

theorem actual (a : event (table P) (trace (table P) (true::v)) t) :
    ∃k u,opening (table P) (true::v) k u ∧ line (table P) (true::v) k=[] ∧
      t=date (table P) (true::v) k u ∧ t≤16*2^k*u ∧ period (table P)*(2^k)^3<2*u := by
  obtain ⟨j,b⟩ := heard a
  obtain ⟨k,u,o,g⟩ := Empty.last (p:=table P) (w:=true::v) (k:=j) b
  have i : 0<k := Empty.beforeEnd (j:=0) (by change true::v≠[];simp) g
  have h := unique a (terminal o g)
  exact ⟨k,u,o,g,h,by rw [h];exact overhead o (every o i).2.1⟩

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

end Rule30.TrackLyric.West.Probe.Stretch
