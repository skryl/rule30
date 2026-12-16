import Rule30.DoubleRelayBobbinTrackRetryProbe

/-! At any ordinary moving opening test a prescribed nonempty word.
The number of raw cell tests is independent of the command index. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Contact
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

def tests (d : Nat) (x : Row) (n t : Nat) (u : Word) :=
  (Retry.probes (Queue.board d x) (3*n) u).map (Retry.Probe.later t)

def matchWord (size d : Nat) (x : Row) (n : Nat) (u : Word) :=
  ∃t,Open size d x n t ∧ Retry.inspect x (tests d x n t u)=true

theorem total (d : Nat) (x : Row) (n t : Nat) (u : Word) :
    (tests d x n t u).length=u.length+1 := by
  rw [tests,List.length_map,Retry.count]

variable {p : CTS.Program} {w : Word} {n t : Nat}

theorem Open.inspect (o : Open p.size (Queue.data p).length ((Queue.code p).row w) n t)
    (u : Word) :
    Retry.inspect ((Queue.code p).row w)
      (tests (Queue.data p).length ((Queue.code p).row w) n t u)=true ↔
      (iterateSource CTS.next (CTS.initial p w) n).tape=u := by
  rw [tests,(Queue.fixedClock (Queue.ready p w)).1]
  exact Retry.opening o u

theorem matchWord_iff (u : Word) (h : u≠[]) :
    matchWord p.size (Queue.data p).length ((Queue.code p).row w) n u ↔
      (iterateSource CTS.next (CTS.initial p w) n).tape=u := by
  constructor
  · rintro ⟨t,o,g⟩
    exact (o.inspect u).mp g
  intro g
  obtain ⟨t,o⟩ := opens (p:=p) (w:=w) (n:=n) (by rw [CTS.halted,g];exact h)
  exact ⟨t,o,(o.inspect u).mpr g⟩

end Rule30.DoubleRelay.Bobbin.Track.Contact
