import Rule30.TwoFiveWrittenDigit

/-! Expose a guarded high bit of an arbitrarily wide conditional
subtraction. The digit reader works even when the final borrow
on both inputs is the same. -/
namespace Rule30.Two.Feedback.Five.Written
open Rotor.Front (shift)
open Rotor.Front.Pair.Compass.DoubleTape
open Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
open Direction.Cascade (Digit Train closing mirrored)
open Routing.Op (LeftEq)
open Ruler (frame)

variable {x y : Row} {d : Rearm.Command}

theorem train (h : Rearm.Loaded x d) :
    Train (frame (Rearm.inlet x d.count) 5930) 166 (Joint.digits d.k d.a) := by
  let z := Rearm.inlet x d.count
  let y := Rearm.twin x d.count d.k
  have low (i : Int) (hi : i<170) : frame z 5930 i=frame y 5930 i := by
    rw [show 5930=5922+8 by decide,Ruler.add z,Ruler.add y]
    apply light_cone
    exact fun j _ top => h.1.twinEnd d.k _ (by omega)
  obtain ⟨_,_,_,_,_,_,guard,t⟩ := Transfer.Active.foreground h.live (Nat.zero_le _)
  rw [Nat.mul_zero,Ruler.origin] at guard t
  exact t.copy (fun _ _ hi => low _ (by omega)) ((low _ (by decide)).trans guard)

theorem top (h : Rearm.Loaded (Rearm.align x d) d) (pos : 0<d.k) :
    Known (d.tile.exit x) 0 ∧
      (d.tile.exit x 3=true ↔ 2*4^d.k≤Stationary.value d x) := by
  let z := Rearm.inlet (Rearm.align x d) d.count
  let r := frame (frame z 5930) (8*d.k)
  let j := (166:Int)-16*d.k
  have f := terminal (train h) (by rw [Joint.length];assumption)
  rw [Joint.length] at f
  change Known r j ∧ closing (frame z 5930) 166 d.k<4^d.k ∧
    (r (j+3)=true ↔ 2*4^(d.k-1)≤closing (frame z 5930) 166 d.k) at f
  have e (i : Int) : d.tile.exit x i=r (j+i) := by
    change shift (frame x d.ticks) (-(d.cells:Int)) i=_
    rw [←Rearm.shift_next,Rearm.next,shift,Rearm.Command.ticks,Rearm.duration,
      Ruler.add,Ruler.add _ 5930]
    exact congrArg r (Int.add_comm i j)
  rcases f with ⟨⟨v,q,a⟩,s,b⟩
  constructor
  · refine ⟨v,q,fun i hi => ?_⟩
    rw [e,Int.zero_add,a i hi]
  rw [e,b]
  change _ ↔ _≤mirrored (Transfer.closing z d.k) (d.k+1)
  rw [Transfer.closing,mirrored,mirrored,Nat.pow_succ]
  have small : Transfer.value (frame z 5922)<4 := by
    rw [Transfer.value,Direction.rawPair]
    cases frame z 5922 183 <;> cases frame z 5922 182 <;> decide
  have pow : 4^d.k=4^(d.k-1)*4 := by
    rw [←Nat.pow_succ,show (d.k-1).succ=d.k by omega]
  omega

def acted (d : Rearm.Command) (q : Bool) :=
  decide (2*4^d.k+(!q).toNat≤d.a+Stationary.base d*(d.apply q).toNat)

def load (d : Rearm.Command) (y : Row) := d.tile.make (sensor.load y)
def finish (d : Rearm.Command) (x : Row) := Guarded.after x (d.ticks+9) (d.cells+11)

structure Trace (d : Rearm.Command) (x : Row) : Prop where
  step : Rearm.Step (Rearm.align x d) d
  packet : Known (d.tile.exit x) 0
  borrow : d.tile.exit x 0=d.apply (x 0)
  written : d.tile.exit x 3=true ↔ 2*4^d.k≤Stationary.value d x
  sent : finish d x 0=d.tile.exit x 3

theorem Trace.output (h : Trace d x) : finish d x 0=acted d (x 0) := by
  have z := Stationary.write h.step
  rw [h.borrow] at z
  rw [h.sent,acted,Bool.eq_iff_iff,decide_eq_true_eq,h.written]
  omega

theorem send (h : LeftEq x (load d y)) (g : x 1=true) (pos : 0<d.k) :
    Trace d x ∧ LeftEq (finish d x) y ∧ finish d x 1=true := by
  have l := Rearm.tile.load (d:=d) (y:=sensor.load y) h g
  obtain ⟨p,b⟩ := top l pos
  obtain ⟨a,k,u,_⟩ := d.tile.send (y:=sensor.load y) h g
  change LeftEq (d.tile.exit x) (sensor.load y) at k
  obtain ⟨m,z⟩ := Routing.Op.readied safe k
  have e : Guarded.after (d.tile.exit x) 9 11=finish d x := by
    rw [Guarded.Tile.exit,Guarded.after_after];rfl
  obtain ⟨v,r⟩ := sense p m
  rw [e] at v r
  refine ⟨⟨a,p,u,b,v⟩,fun i hi => ?_,r⟩
  rw [←e,Guarded.after,shift,frame,
    show i+ -↑(11:Nat)+↑(9:Nat)=i+↑(9:Nat)-↑(11:Nat) by omega]
  exact z i hi

def tile (d : Rearm.Command) (pos : 0<d.k) : Guarded.Tile where
  ticks := d.ticks+9
  cells := d.cells+11
  pos := by omega
  act := acted d
  make := load d
  Observed x := Trace d x
  preserve := by
    intro u v n h
    rw [Nat.add_assoc]
    exact d.tile.preserve (Routing.Op.preserve safe h)
  send := by
    intro x y h g
    obtain ⟨a,b,c⟩ := send h g pos
    exact ⟨a,b,a.output,c⟩

end Rule30.Two.Feedback.Five.Written
