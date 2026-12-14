import Rule30.WatchRelayRun
import Rule30.WatchGuardReturn

/-!
A single stationary 01 probe observes a train of moving countdowns.
The final twelve-cell return is long enough to rule out every earlier
report, even though the preceding stages have distinct origins.
-/
namespace Rule30.Watched.Control.Fifteen.Relay

open Store FeedRail
open Twelve.Guard (distance returned deadline rail)

def literal (q : Bool) (z : Nat) := (if q then 53 else 82)+2^12*z

theorem literal_held (q : Bool) (z : Nat) : Held (literal q z) q := by
  have a : literal q z%2^12=(if q then 53 else 82) := by unfold literal;split <;> omega
  refine ⟨?_,?_⟩
  · rw [Locked,a];cases q <;> decide
  rw [initial _ 12 0 (by decide),a]
  cases q <;> decide

def load (ss : List Stage) (w : Nat) (cs : List Nat) :=
  shift (distance (cost ss)) (start ss (rail (cost ss) cs) w)
def result (ss : List Stage) (w : Nat) := returned (cost ss) (finalWord ss w)
def full (ss : List Stage) (w : Nat) (ops : List Instruction) :=
  load ss w (train ops probe)

variable {w : Nat} {q : Bool}

theorem deliver (h : Held w q) (ss : List Stage) (cs : List Nat) :
    Held (result ss w) (evaluate ss q) ∧
    Gap (load ss w cs) (deadline (cost ss)) (input cs (result ss w)) :=
  Twelve.Guard.shield (completes h ss (rail (cost ss) cs)).1 cs
    (fun p => start ss p w) (fun p => (completes h ss p).2)

theorem schedule (h : Held w q) (ss : List Stage) (ops : List Instruction) :
    match verdict ops (evaluate ss q) with
    | none => ¬alarm.eventually (full ss w ops)
    | some i => First (full ss w ops) (deadline (cost ss)+(100*i+1)) := by
  obtain ⟨u,g⟩ := deliver h ss (train ops probe)
  have p := exact_time ops u
  cases e : verdict ops (evaluate ss q) <;> rw [e] at p
  · exact mt g.eventual.mp p
  rename_i i
  exact g.completes (n:=100*i+1) p

theorem registers (h : Held w q) (xs ys : List Stage) (s : Stage) (cs : List Nat) :
    let ss := xs++s::ys
    let z := load ss w cs
    let t := cost xs
    let d : Int := ↑(distance (cost ss))+↑(length ys)
    let x := d+↑s.width
    let u := run z t
    let v := run z (t+s.cut)
    let y := run z (t+s.duration)
    u x=(!s.bit) ∧ u (x+1)=false ∧ u (x+2)=evaluate xs q ∧
    v (d+3)=(u (x+2) && !u x) ∧ v (d+5)=(!v (d+3)) ∧ y (d+2)=v (d+5) ∧
    run z (deadline (cost ss)) 2=evaluate ss q := by
  have a := ports h xs ys s (rail (cost (xs++s::ys)) cs)
  obtain ⟨p,g⟩ := deliver h (xs++s::ys) cs
  dsimp only
  rw [g.eq,stored _ p]
  simp only [and_true,load,moved,shift,Int.add_assoc,
    show ∀ n : Nat, ∀ r : Int, ↑n+r-↑n=r by intros;omega]
  exact a

end Rule30.Watched.Control.Fifteen.Relay
