import Rule30.WatchHeadRatesMarks

/-!
Every old result is in the next load. The marked positions and
the arbitrary payload return at the same time. Positions here
are ordinary physical sites on a single orbit.
-/
namespace Rule30.HeadRates
open Ruler (frame)

def tick (n : Nat) := 736*n

namespace State
variable (s : State) (p : List Bool) (n : Nat)

def row := run (seed s p) (tick n)

theorem port : Port (frame (seed s p) (tick n)) (tape s.a p) (s.visit n).bits := by
  induction n with
  | zero =>
    rw [show tick 0=0 from rfl,Ruler.origin]
    exact (initial p s).2
  | succ n ih =>
    rw [show tick (n+1)=tick n+736 by simp [tick,Nat.mul_succ],Ruler.add,visit,update]
    exact command ih

theorem edge : Center.Edge (s.row p n) (-27-↑(tick n)) :=
  (initial p s).1.after _

theorem fields : raw (s.row p n) (tick n)=(s.visit n).bits := by
  have a := read (s.port p n)
  rw [raw,frame] at a
  rw [row,raw]
  simpa only [show ∀ j : Int, 0-j+↑(tick n)=↑(tick n)-j by intro;omega] using a

theorem marks (i : Lane) (k : Nat) :
    s.row p n (mark i k+↑(tick n))=decide (k=s.a i) := by
  have a := (s.port p n).high (mark i k) (by unfold mark;omega)
  exact a.trans (marker _ _ _ _)

theorem payload (k : Nat) :
    s.row p n (spare k+↑(tick n))=p[k]?.getD false := by
  have a := (s.port p n).high (spare k) (by unfold spare;omega)
  exact a.trans (data _ _ _)

theorem advance : run (s.row p n) 736=s.row p (n+1) := by
  rw [row,row,←run_add,show tick (n+1)=tick n+736 by simp [tick,Nat.mul_succ]]

theorem operation :
    raw (run (s.row p n) 736) (tick (n+1))=(raw (s.row p n) (tick n)).next := by
  rw [s.advance,s.fields,s.fields,visit,update]

end State
end Rule30.HeadRates
