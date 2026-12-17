import Rule30.TrackLyricWestProbeVisit

/-! The rolling implementation. The survey supplies only the length.
The current buffer is overwritten in full at every productive write.
The unique report is at the genuine terminal Queue launch. -/
namespace Rule30.TrackLyric.West.Probe.Roll
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1500

def event (p : CTS.Program) (f : Nat → Pair) (t : Nat) :=
  ∃N j,found p f N ∧ t=Clock.boot p N+j ∧ pulse p f (Clock.boot p N) (N+12) j
def accepts (p : CTS.Program) (x : Row) := ∃t,event p (signal x) t

variable {P v w : Word} {p : CTS.Program} {k t u : Nat}

theorem unique (g : event p (trace p w) t) (d : event p (trace p w) u) : t=u := by
  obtain ⟨a,i,m,rfl,r⟩ := g
  obtain ⟨b,j,n,rfl,s⟩ := d
  obtain rfl := (learned ..).mp m
  obtain rfl := (learned ..).mp n
  rw [once r s]

theorem terminal (o : opening (table P) (true::v) k t) (b : line (table P) (true::v) k=[]) :
    event (table P) (trace (table P) (true::v)) t := by
  have h : 0<k := Empty.beforeEnd (j:=0) (by change true::v≠[];simp) b
  obtain ⟨l,j,rfl,r⟩ := every o h
  exact ⟨_,j,(learned ..).mpr rfl,rfl,
    stopAt r (Nat.le_of_lt (inside o l).1) (changeEmpty o l b)⟩

theorem heard (a : event (table P) (trace (table P) (true::v)) t) :
    Halts CTS.next CTS.halted (CTS.initial (table P) (true::v)) := by
  obtain ⟨N,i,e,h,b⟩ := a
  obtain rfl := (learned ..).mp e
  apply Classical.byContradiction
  intro z
  obtain ⟨u,o⟩ := Contact.opens (p:=table P) (w:=true::v) (n:=t+1) (fun g => z ⟨_,g⟩)
  obtain ⟨_,j,rfl,r⟩ := every o (Nat.succ_pos _)
  have l := o.long
  have d := since (by rw [r];simp) b
  omega

theorem actual (a : event (table P) (trace (table P) (true::v)) t) :
    ∃k,opening (table P) (true::v) k t ∧ line (table P) (true::v) k=[] := by
  obtain ⟨j,b⟩ := heard a
  obtain ⟨k,u,o,g⟩ := Empty.last (p:=table P) (w:=true::v) (k:=j) b
  rw [unique a (terminal o g)]
  exact ⟨_,o,g⟩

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

theorem discard (p : CTS.Program) (N : Nat) :
    Station.deadline p N+radius p (N+12)<Clock.boot p N := by
  rw [Station.deadline,radius,Clock.boot,units,Nat.pow_add,
    show (8:Nat)^12=68719476736 by rfl,Nat.mul_add _ 1,Nat.mul_one,
    ←Nat.mul_assoc _ _ 39268272548,←Nat.mul_assoc _ _ 68719476736,
    Nat.mul_assoc 9,Nat.mul_assoc 16 _ (8^N),Nat.mul_assoc 12]
  have := nonzero p
  rw [Nat.mul_assoc 16]
  omega

end Rule30.TrackLyric.West.Probe.Roll
