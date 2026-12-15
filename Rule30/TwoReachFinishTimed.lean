import Rule30.TwoReachFinishSelect
import Rule30.TwoFiveVelocityChain

/-!
A terminal two-instruction decision changes actual elapsed time.
Both durations hand off the same pending adaptive program, with a
guarded copy of the answer. No pending card uses the answer as a
compile-time argument.
-/
namespace Rule30.Two.Reach.High.Finish
open Rule30.Two.Feedback.Five
open Rule30.Two.Feedback.Five (Device)
open Ray (Label Table)
open Routing.Op (Pins)
open Recurrent (frame toggle)
open Adaptive (Card)

variable {m : Nat}

def lag (k : Nat) (ds : List Card) (q : Bool) :=
  (Adaptive.branch false k).ticks (Adaptive.cells ds) q

def gap (k : Nat) (ds : List Card) := 129280*Adaptive.limit k (Adaptive.cells ds)

theorem slower (k : Nat) (ds : List Card) :
    lag k ds true=lag k ds false+gap k ds ∧ 0<gap k ds :=
  ⟨Adaptive.branch.delta false k _,Nat.mul_pos (by decide) (Adaptive.limit.pos _ _)⟩

def lane (k : Nat) (ds : List Card) := Adaptive.tape (Adaptive.branch false k::ds)
def width (k : Nat) (ds : List Card) := (Adaptive.branch false k).cells (Adaptive.cells ds)

def arrival (k : Nat) (ds : List Card) (q : Bool) (x : Row) :=
  Guarded.after x (lag k ds q) (width k ds)

structure Timed (k : Nat) (ds : List Card) (q : Bool) (x : Row) : Prop where
  live : x 0=q
  motion : Adaptive.Timed x (Adaptive.limit k (Adaptive.cells ds))
  tape : Pins (arrival k ds q x) (Adaptive.cells ds) (Adaptive.tape ds)
  sent : arrival k ds q x 0=q
  guard : arrival k ds q x 1=true
  ready : Adaptive.Valid (arrival k ds q x) ds
  answer : Guarded.after (arrival k ds q x) (Adaptive.ticks ds q) (Adaptive.cells ds) 0=
    Adaptive.compute ds q

theorem timed {k : Nat} {ds : List Card} {q : Bool} {x : Row}
    (e : Emits x (lane k ds) q) : Timed k ds q x := by
  have v := (Adaptive.branch false k).send (w:=Adaptive.cells ds)
    (x:=x) (y:=Adaptive.tape ds) (fun i _ hi => e.1 i hi) e.2.2
  rw [e.2.1,show (Adaptive.branch false k).act q=q by cases q <;> rfl] at v
  obtain ⟨a,b,c,d⟩ := v
  have f := Adaptive.runTape ds b d
  rw [c] at f
  exact ⟨e.2.1,a,b,c,d,f.1,f.2.1⟩

theorem coordinate (k : Nat) (ds : List Card) (q : Bool) (d : Device) (x : Row) (j : Int) :
    let l := lag k ds q
    arrival k ds q (send x d) j=
      run x (13*d.cost+2+l) (j+2-6*d.cost+l-width k ds) := by
  have a : send x d=fun r => run x (13*d.cost+2) (r-(6*d.cost-2)) := by
    funext r
    rw [position]
    congr 1;omega
  rw [a]
  dsimp only
  unfold arrival Guarded.after Rotor.Front.shift Ruler.frame
  rw [Recurrent.translate,←run_add]
  congr 1;omega

theorem forward (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat) (g : Label m → Bool)
    (k : Nat) (ds : List Card) :
    Timed k ds (yes p s n g) (send (input t p s n g (lane k ds)) (device t p s n g)) :=
  timed (launch _ _ _ _ _ _)

namespace Select

def x (t i : Nat) (b : Bool) (k : Nat) (ds : List Card) :=
  input t table (start t i b) (horizon i) (halt table) (lane k ds)

def y (t i : Nat) (b : Bool) (k : Nat) (ds : List Card) :=
  toggle (frame (x t i b k ds) (front t table (start t i b) (horizon i)).cost) 7

theorem steer (t i : Nat) (b : Bool) (h : 0<t) (k : Nat) (ds : List Card) :
    let s := start t i b
    let n := horizon i
    Timed k ds b (send (x t i b k ds) (device t table s n (halt table))) ∧
    Timed k ds (!b) (send (y t i b k ds) (terminal t table s n (halt table))) := by
  have a := launch t table (start t i b) (horizon i) (halt table) (lane k ds)
  have c := counterfactual t table (start t i b) (horizon i) (halt table) (lane k ds)
    (enabled t i b h)
  rw [answer _ _ _ h] at a
  rw [exchange _ _ _ h] at c
  exact ⟨timed a,timed c⟩

theorem same_departure (t i : Nat) (b : Bool) :
    let s := start t i b
    let n := horizon i
    13*(device t table s n (halt table)).cost+2=
      onset t s.pc n+(13*(terminal t table s n (halt table)).cost+2) := by
  dsimp only
  rw [device,Device.cost_seq,front,lead_cost,onset]
  omega

end Select
end Rule30.Two.Reach.High.Finish
