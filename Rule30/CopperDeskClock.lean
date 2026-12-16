import Rule30.CopperDeskWave

/-! A clock shift of one or two whole periods does not create an extra alarm. -/
namespace Rule30.Copper.Desk
open Rotor.Front.Pair.Compass hiding bit base clock after
open Queue.Flare
open Queue.Flare.Drift.Meet (station)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (base trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit deadline)
open Packet (Has evolve)
open ForwardLoom.Bobbin.Fifo
open Center.Reverse (word)
set_option Elab.async false

variable {x : Row} {k : Nat} {a b c d e : Bool}

theorem Pad.off (h : Pad x k a b c d) (l : 0<k)
    (g : output a b c d e=false) : Quiet (column x k e) := by
  intro t
  by_cases u : t<55
  · exact h.early l u _
  have q := (h.block g).keep (by decide) (t-22)
  rw [slideRun,←run_add] at q
  have z := q.1 (2-(base k+4)) (by unfold base;omega)
  rw [slide,Int.sub_add_cancel,show 21+(t-22)=t-1 by omega] at z
  rw [column,splice,if_neg (by omega),trace,z,clock]
  exact same (by unfold base;omega)

theorem Pad.on (h : Pad x k a b c d) (l : 0<k)
    (g : output a b c d e=true) : Hit (column x k e) (deadline k+offset a c d e) := by
  have sz := size a c d e
  have pos : 1≤deadline k+offset a c d e := by unfold deadline;omega
  have stop : clock (deadline k+offset a c d e)=true := by
    rw [clock,same (j:=40+39*50) (by unfold deadline;omega)];decide
  have pen : clock (deadline k+offset a c d e-1)=false := by
    rw [clock,same (j:=40+39*49) (by unfold deadline;omega)];decide
  have jump (t : Nat) (u : 33+offset a c d e≤t) :
      column x k e t=run (change x k e) (32+offset a c d e+(t-(33+offset a c d e))) 2 := by
    rw [column,splice,if_neg (by omega),trace,
      show t-1=32+offset a c d e+(t-(33+offset a c d e)) by omega]
  refine ⟨?_,?_,stop,pos,pen⟩
  · intro t b
    by_cases u : t<55
    · exact h.early l u _
    rw [jump t (by omega)]
    by_cases v : t=deadline k+offset a c d e-1
    · rw [v,pen]
      exact Column.contact (h.flight g _) (by unfold deadline flightTime;omega)
    rw [Column.incoming (h.flight g (t-(33+offset a c d e)))
      (by unfold deadline at b v;unfold flightTime;omega),Column.idle,clock]
    exact same (by unfold Column.offset site;omega)
  rw [jump _ (by unfold deadline;omega)]
  exact Column.contact (h.flight g _) (by unfold deadline flightTime;omega)

end Rule30.Copper.Desk
