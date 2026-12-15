import Rule30.CompassBellCrestTempoFieldCarryDuetDecision
import Rule30.HiddenTileOakInstall

/-! A finite series of two-contact operations ending on an infinite period-101
stock. The last turn sends its result into the stock. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Coda
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)


open Fir (view)

def build (m : Menu) (j : Nat) : Nat → Row
  | 0 => Choral.cover (m j) Oak.terminal
  | d+1 => (Choral.turn (m j)).make (build m (j+1) d)

def start (m : Menu) (n : Nat) : Row := fun i =>
  if i<0 then build m 0 n i else decide (i=1)

def Ends (x : Row) (n : Nat) (s : Bool) :=
  Oak.Last (view (run x (Recur.anchor n)) (-8697)) s

variable {m : Menu} {j n k t : Nat} {x : Row} {s : Bool}

theorem prepared (m : Menu) (n : Nat) : LeftEq (start m n) (build m 0 n) ∧ start m n 0=false :=
  ⟨fun _ l => if_pos l,by simp [start]⟩

theorem pass (h : LeftEq x (build m j (n+1))) :
    LeftEq (run x period) (build m (j+1) n) ∧ run x period 0=Recur.result (x 0) (m j) := by
  rw [build,Choral.turnMake] at h
  have p := (Choral.emitted h).returned
  rwa [Recur.home] at p

theorem loaded (l : k≤n) : LeftEq (Recur.gate (start m n) k) (build m k (n-k)) ∧
    Recur.gate (start m n) k 0=Recur.state m false k := by
  induction k with
  | zero => exact prepared m n
  | succ k ih =>
    obtain ⟨p,a⟩ := ih (by omega)
    rw [show n-k=n-(k+1)+1 by omega] at p
    rw [Recur.later,Recur.state,←a]
    exact pass p

theorem endPoint (m : Menu) (n : Nat) : Ends (start m n) n (emits m false n) := by
  obtain ⟨a,b⟩ := loaded (m:=m) (Nat.le_refl n)
  rw [Nat.sub_self,build] at a
  have p := Choral.emitted a
  rw [b,Recur.out,Recur.gate,←run_add] at p
  exact p

theorem Ends.wave (h : Ends x n s) (t : Nat) :
    run x (Recur.anchor n+t) Oak.station=Oak.wave s t := by
  have p := Oak.Last.wave h t
  rw [Fir.view_run,view,←run_add] at p
  exact p

theorem past (m : Menu) (n : Nat) :
    Oak.Base (start m n) (-8800-7*↑(Recur.anchor n)) (100-10*↑(Recur.anchor n)) :=
  Oak.background (Oak.Last.base (endPoint _ _))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Coda
