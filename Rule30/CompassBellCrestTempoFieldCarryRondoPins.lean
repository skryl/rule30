import Rule30.CompassBellCrestTempoFieldCarryRondoActive

/-! Critical cells on the way from the marker to the terminal pop. Each station uses the same two sites and the same four offsets. -/
namespace Rule30.ForwardLoom.Rondo
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay Stage crossing trace Pulse Off)
open Canal.Chime (Input key)
open Packet (Has)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Watched.Control.Seven.Edge.Sound (face beat)

variable {x : Row} {b : Int} {T i j : Nat} {d : Stage} {ds : List Stage} {v p : Nat}

def Diagnostic (i j : Nat) :=
  (i=108 ∧ j=7) ∨ (i=110 ∧ j=7) ∨ (i=117 ∧ j=4) ∨ (i=119 ∧ j=4)

def toggled (x : Row) (b : Int) (i j : Nat) := flip (run x i) (b+1+↑j)

theorem veto (a : Pulse x (b+41)) (l : i≤129) (e : (12+i)%13=p%13)
    (h : (station i).bits<2^(station i).fixed)
    (g : shut p d ds=true) (q : clean d ds=true) (r : d.width≤(station i).fixed)
    (k : v∈d.free) (z : ((station i).bits ^^^ 2^j)%2^d.width=d.val v) :
    Off (toggled x b i j) b ∧ Mute (toggled x b i j) b := by
  obtain ⟨s,u⟩ := stage a l
  have m := Beacon.reversed (west (s.phase e) (low u h)) (b+1+↑j)
  rw [Canal.complement] at m
  have y := supplied m (by omega : b+↑d.width≤b+↑(station i).fixed) k z
  have f := (m.trim (by omega : b≤b+↑(station i).fixed)).copy (Canal.lower _ _ _)
  exact ⟨closed f y g,safeTable f y g q⟩

theorem critical (a : Pulse x (b+41)) (l : Diagnostic i j) :
    Off (toggled x b i j) b ∧ Mute (toggled x b i j) b := by
  rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact veto a (v:=23) (by decide) (by decide) (by decide +kernel) admit108
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  · exact veto a (v:=14) (by decide) (by decide) (by decide +kernel) admit110
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  · exact veto a (v:=41) (by decide) (by decide) (by decide +kernel) admit117
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  exact veto a (v:=32) (by decide) (by decide) (by decide +kernel) admit119
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

theorem Wired.pin (a : Wired x T) (l : Diagnostic i j) (t : Nat) :
    face (Carol.changed x (T+i) (1+↑j) t)=beat t := by
  have u : i≤129 := by unfold Diagnostic at l;omega
  have p : Pulse (run x T) (0+41) := a.2.1.2
  have v := (critical p l).1
  rw [toggled,←run_add,Int.zero_add] at v
  apply a.flat u _ v
  intro k
  rw [Tower.Sentry.flip,Tower.trial,if_neg (by omega),run_add]
  exact ((stage p u).1.phase (by have := a.2.2;omega)) k

theorem Wired.erase (a : Wired x T) (l : Diagnostic i j) (u : i≤117) (t : Nat) :
    ¬Popped (Carol.changed x (T+i) (1+↑j) t) 0 := by
  intro g
  exact (by
    have e := g.signature
    rw [Carol.changed,Canal.Chime.splice] at e
    split at e
    · exact a.drains.2.2 _ (by omega) e
    have p : Pulse (run x T) (0+41) := a.2.1.2
    have v := (critical p l).2
    rw [toggled,←run_add,Int.zero_add] at v
    exact v _ e)

end Rule30.ForwardLoom.Rondo
