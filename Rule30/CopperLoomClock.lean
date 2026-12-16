import Rule30.CopperLoomSignal

/-! The receiver looks at one cell on every tick from initialization. The quiet trace is the eleven-tick clock forever. -/
namespace Rule30.Copper.Loom
open Rotor.Front.Pair.Compass hiding bit base clock
open Queue.Flare
open Queue.Flare.Drift.Meet (station)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (base trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit deadline)
open Packet (Has evolve)
open ForwardLoom.Bobbin.Fifo
open Center.Reverse (word)
set_option Elab.async false

variable {x : Row} {k m : Nat} {a b c : Bool}

theorem Pad.flight (h : Pad x k a b) (d : (a || b)=true) (e : output a b c=true)
    (t : Nat) : Wave (run (change x k c) (23+t)) (site (22*k)) t := by
  have g := h.send d e
  have z : Wave (run (change x k c) 23) (base k) 0 := by
    rw [Wave,show center (base k) 0=base k by simp [center]]
    refine ⟨g.1,?_⟩
    rw [←Port.shrink _ _ 10 5 (by decide),g.2]
    decide
  rw [run_add,show site (22*k)=base k by unfold site base;omega]
  simpa only [Nat.zero_add] using z.run t

theorem Pad.off (h : Pad x k a b) (l : 0<k) (d : (a || b)=true)
    (e : output a b c=false) : Quiet (column x k c) := by
  intro t
  by_cases u : t<33
  · exact h.early l _ u
  rw [column,splice,if_neg (by omega),trace,show t-10=6+(t-16) by omega,
    h.secure d e (by unfold base;omega),show 16+(t-16)=t by omega];rfl

theorem Pad.on (h : Pad x k a b) (l : 0<k) (d : (a || b)=true)
    (e : output a b c=true) : Hit (column x k c) (deadline k) := by
  have pos : 1≤deadline k := by unfold deadline;omega
  have stop : clock (deadline k)=true := by
    rw [clock,same (j:=40+39*50) (by unfold deadline;omega)];decide
  have pen : clock (deadline k-1)=false := by
    rw [clock,same (j:=40+39*49) (by unfold deadline;omega)];decide
  have jump (t : Nat) (u : 33≤t) :
      column x k c t=run (change x k c) (23+(t-33)) 2 := by
    rw [column,splice,if_neg (by omega),trace,show t-10=23+(t-33) by omega]
  refine ⟨?_,?_,stop,pos,pen⟩
  · intro t b
    by_cases u : t<33
    · exact h.early l _ u
    rw [jump t (by omega)]
    by_cases g : t=deadline k-1
    · rw [g,pen]
      exact Column.contact (h.flight d e _) (by unfold deadline flightTime;omega)
    rw [Column.incoming (h.flight d e (t-33))
      (by unfold deadline at b g;unfold flightTime;omega),Column.idle,clock]
    exact same (by unfold Column.offset site;omega)
  rw [jump _ (by unfold deadline;omega)]
  exact Column.contact (h.flight d e _) (by unfold deadline flightTime;omega)

end Rule30.Copper.Loom
