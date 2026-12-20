import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnRun

/-!
Two consumers of the same generated NOR. The moving register's
mode is the complement of the stationary input. A change at the
single contact site selects its other mode for every visit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn
open Ruler (frame)
open Packet (Has)
open Guard.Octet (runReg)
open HiddenTile.Relay (put)
open LampStop.Borrow.Toggle
set_option maxHeartbeats 2100000
set_option maxRecDepth 6800

def tick (r k : Nat) := r+(156+12288*k)
def siteAt (k : Nat) : Int := 161+↑(12288*k:Nat)
def signal (x v : Bool) (n k : Nat) := Guard.Stride.output (!x) (decide (k=n)) v
def value (x y a : Bool) (k : Nat) := runReg (!x) (!a) (register x y a) k

structure Control (z w : Row) (r n : Nat) (v x y a : Bool) : Prop where
  land : Contact.Landed z w a r
  visits : ∀k,k≤n → Has (Rule30.run z (tick r k)) (siteAt k) 5
    (Guard.Octet.output (signal x v n k) (!a) (value x y a k))

variable {z w : Row} {x y a v : Bool} {n k r : Nat}

theorem deliver (h : Input (view (Rule30.run z r) 1) x y a n v)
    (c : Contact.Landed z w a r) : Control z w r n v x y a := by
  obtain ⟨u,p⟩ := h.ready
  refine ⟨c,?_⟩
  intro k l i s
  have g := Guard.Octet.seen (b:=!x) (d:=!a) (q:=register x y a) u p l i s
  rw [←Ruler.add,focus,view,frame,
    show 12+(144+12288*k)=156+12288*k by omega,←run_add,
    show (1:Int)+(201-197+↑i)+↑(156+12288*k:Nat)=siteAt k+↑i by unfold siteAt;omega] at g
  exact g

theorem live (w : Row) (n : Nat) (v x y : Bool) :
    Control (board w n v x y) w 1 n v x y (result x y) := by
  refine deliver ?_ (launch _ _ _ _)
  rw [show view (Rule30.run (board w n v x y) 1) 1=frame (board w n v x y) 1 by
    funext i;rw [view,frame,Int.add_comm,Int.natCast_one]]
  exact input w n v x y

def trial (z : Row) (d : Bool) := put (Rule30.run z 1) 7 d

theorem support (z : Row) (d : Bool) (i : Int) :
    trial z d i=if i=7 then d else Rule30.run z 1 i := rfl

theorem overwrite : ∀x y a d : Bool,∀i : Fin 197,
    (word x y d).testBit i.val=
      if i.val=2 then d else (word x y a).testBit i.val := by decide +kernel

theorem branch (w : Row) (n : Nat) (v x y d : Bool) :
    Control (trial (board w n v x y) d) w 0 n v x y d := by
  apply deliver
  · have g := input w n v x y
    refine ⟨?_,g.2.east ?_⟩
    · intro i l
      have e := overwrite x y (result x y) d ⟨i,l⟩
      dsimp only at e
      rw [e,g.1 _ l,frame,Rule30.run,view,support]
      split
      · rw [if_pos (by omega)]
      rw [if_neg (by omega),show (4:Int)+↑i+↑(1:Nat)=1+(4+↑i) by omega]
    intro i l
    rw [Rule30.run,view,support,if_neg (by omega),frame,Int.add_comm,Int.natCast_one]
  refine ⟨fun _ l=>by omega,?_,?_⟩
  · intro i l
    rw [Rule30.run,support,if_neg (by omega)]
    exact (live w n v x y).land.west i l
  rw [Rule30.run,support,if_pos rfl]

theorem decode : ∀q : Guard.Octet.Data,∀b d : Bool,
    let u := Guard.Octet.output b d q
    4*(u.testBit 0).toNat+2*(u.testBit 1).toNat+(u.testBit 3).toNat=q.val ∧
    u.testBit 2=d ∧ u.testBit 4=b := by decide +kernel

theorem Control.read (h : Control z w r n v x y a) (l : k≤n) :
    let b := Rule30.run z (tick r k)
    Dual.state b (siteAt k)=(value x y a k).val ∧
      b (siteAt k+2)=(!a) ∧ b (siteAt k+4)=signal x v n k := by
  dsimp only [Dual.state]
  have q := h.visits k l
  have f := q 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at f
  erw [←f,←q 1 (by decide),←q 3 (by decide),←q 2 (by decide),←q 4 (by decide)]
  exact decode _ _ _

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn
