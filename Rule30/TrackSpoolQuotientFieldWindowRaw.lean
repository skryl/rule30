import Rule30.TrackSpoolQuotientFieldWindowCheck
import Rule30.TrackSpoolQuotientFieldWindowOrbit

/-!
Two raw intervals of the same train perform two distinct operations.
The decrement is active on a zero decision. The Toffoli gate is
active on a one decision. The low data bit occupies the eastern
site. The high bit occupies its immediate western neighbor.
-/
namespace Rule30.TrackSpool.Quotient.Field.Window
open LampStop.Octave (Op)
open HiddenTile.Fir (view)
open HiddenFollow.Phase.Tap (plane)
open Plan.Packed (ones_bit)
open Ruler (frame)

inductive Order
  | dec
  | gate
  deriving DecidableEq

namespace Order

def schedule : Order → Schedule
  | .dec => subtract
  | .gate => toffoli

def apply (o : Order) (b : Bool) (z : Pair) : Pair := match o with
  | .dec => if b then z else (!z.1,z.2 ^^ !z.1)
  | .gate => (z.1,z.2 ^^ (b && z.1))

theorem decrement : ∀x y : Bool,
    let z := apply .dec false (x,y)
    z.1.toNat+2*z.2.toNat=(x.toNat+2*y.toNat+3)%4 := by decide

theorem valid (o : Order) (b : Bool) :
    (build o.schedule 0 (lane b) 1780).valid=full := by
  cases o <;> cases b <;>
    simp only [schedule,subtract_false,subtract_true,toffoli_false,toffoli_true]

theorem meaning (o : Order) (b : Bool) (i : Nat) (l : i<2388) (z : Pair) :
    (build o.schedule 0 (lane b) 1780).apply i z=o.apply b z := by
  rcases z with ⟨x,y⟩
  cases o <;> cases b <;>
    simp only [schedule,subtract_false,subtract_true,toffoli_false,toffoli_true,
      apply,Map.apply,ones_bit,decide_eq_true l,Nat.zero_testBit]
    <;> cases x <;> cases y <;> rfl

variable (o : Order) (p : Port) (m : Nat)

def enter := epoch p m+fromTick o.schedule p
def leave := epoch p m+toTick o.schedule p
def input := p.ray+↑(o.enter p m)
def output := p.ray+↑(o.leave p m)
def cost := duration o.schedule p

theorem spent : o.enter p m+o.cost p=o.leave p m := by
  rw [enter,cost,duration,leave]
  unfold fromTick toTick start
  omega

theorem bound : o.leave p m<o.enter p (m+1) := by
  have t : 1788<p.period := long ..
  rw [enter,leave,epoch,epoch,Port.tick,Port.tick,Nat.mul_succ]
  unfold fromTick toTick start stop
  omega

def result (x : Row) := pair (run x (o.leave p m)) (o.output p m)
def args (x : Row) := pair (run x (o.enter p m)) (o.input p m)

theorem arbitrary {x : Row} {b : Bool} (h : Matches (frame x (epoch p m)) p b)
    (y : Row) (e : ∀r>o.input p m,y r=run x (o.enter p m) r) :
    pair (run y (o.cost p)) (o.output p m)=o.apply b (pair y (o.input p m)) := by
  let t := o.enter p m
  have a (r : Int) (l : r>p.ray) :
      view y (↑t) r=frame (frame x (epoch p m)) (fromTick o.schedule p) r := by
    rw [view,←Ruler.add,frame,←enter,Int.add_comm]
    exact e _ (by unfold input t;omega)
  have d := act h o.schedule (o.valid b) a
  rw [o.meaning b _ (inside _),plane] at d
  have k : ↑t+(p.ray+↑(o.cost p))=o.output p m := by
    rw [output,←o.spent p m];unfold t;omega
  change pair (view (frame y (o.cost p)) t) p.ray =
      o.apply b (pair (view y t) p.ray) at d
  rw [pair,pair,view,view,view,view,frame,frame,
    show (↑t+p.ray)+↑(o.cost p)=o.output p m by omega,
    show (↑t+(p.ray-1))+↑(o.cost p)=o.output p m-1 by omega,
    show ↑t+p.ray=o.input p m by unfold t input;omega,
    show ↑t+(p.ray-1)=o.input p m-1 by unfold t input;omega] at d
  exact d

theorem run_at {x : Row} {b : Bool} (h : Matches (frame x (epoch p m)) p b) :
    o.result p m x=o.apply b (o.args p m x) := by
  have a := o.arbitrary p m h (run x (o.enter p m)) (fun _ _ => rfl)
  rw [←run_add,o.spent] at a
  exact a

theorem performed (q : Fin 8) (v : List Op) (i : Nat) :
    let x := board q v
    let a := port x v.length i
    o.result a m x=o.apply (bit q v) (o.args a m x) :=
  o.run_at _ _ (match_board q v i m)

end Order
end Rule30.TrackSpool.Quotient.Field.Window
