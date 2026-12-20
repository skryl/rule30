import Rule30.LampStopBorrowToggleContactOctetWideLive
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnEffect

/-!
The same generated NOR that starts a stationary controller also
starts an updated instruction register and an accumulator. The
first seven live cells are determined without reading the program
of the stationary controller or the length of the timing source.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide
open Ruler (frame)
open Packet (Has evolve)
open LampStop.Borrow.Toggle
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8600

def initial (x y a : Bool) : Acc :=
  if a then (if x then (if y then 3 else 2) else 0)
  else if x ^^ y then 3 else 1

def inlet (x y a : Bool) := Plan.Packed.join 1 2 1 (Turn.word x y a)

def spin (w : Nat) : Nat → Nat
  | 0 => w%2^55
  | k+1 => evolve (Plan.Packed.join 1 55 (spin w k) (clock k)) 1 % (2^55)

theorem prepared : ∀ x y a : Bool,
    spin (evolve (inlet x y a) 12) 102=
      code (!x) (!a) (Turn.register x y a) (initial x y a) := by decide +kernel

def sequence (x y a : Bool) (k : Nat) :=
  go (!x) (!a) (Turn.register x y a) (initial x y a) k
def expected (n k : Nat) (v x y a : Bool) :=
  output (Turn.signal x v n k) (!a) (sequence x y a k).1 (sequence x y a k).2
def first (k : Nat) := Turn.siteAt k-2

structure Combined (z w : Row) (r n : Nat) (v x y a : Bool) : Prop where
  control : Turn.Control z w r n v x y a
  visits : ∀ k,k≤n → Has (Rule30.run z (Turn.tick r k)) (first k) 7 (expected n k v x y a)

variable {z w : Row} {x y a d v : Bool} {n k r : Nat}

private theorem rotate {u : Nat} (h : At z 201 n v) (p : Has z 2 55 u) (l : k≤102) :
    Has (frame z k) 2 55 (spin u k) := by
  induction k with
  | zero =>
    rw [spin,Ruler.origin]
    intro m e
    rw [Nat.testBit_mod_two_pow]
    simp only [e,decide_true,Bool.true_and]
    exact p m e
  | succ k ih =>
    have g := (ih (by omega)).append (m:=2) (b:=clock k) (h.drive (by unfold poll;omega))
    have q := Dial.advance (b:=55) g 1 (by decide)
    rw [←Ruler.add] at q
    intro m e
    rw [spin,Nat.testBit_mod_two_pow]
    simp only [e,decide_true,Bool.true_and]
    exact q m e

theorem ready (u : Turn.Input (view (Rule30.run z r) 1) x y a n v)
    (c : Contact.Landed z w a r) :
    let p := frame (view (Rule30.run z r) 1) 12
    At p 201 (128*n) v ∧
      Has (frame p 102) 2 55 (code (!x) (!a) (Turn.register x y a) (initial x y a)) := by
  have b : Has (view (Rule30.run z r) 1) 2 2 1 := by
    intro i l
    rw [view,c.west _ (by omega)]
    have g := Contact.packed w (123+i) (by omega)
    rw [show (-120:Int)+↑(123+i:Nat)=1+(2+↑i) by omega] at g
    rw [g]
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl
  have e : Has (view (Rule30.run z r) 1) 2 199 (inlet x y a) := b.append (m:=197) u.1
  have f := Dial.advance (b:=55) e 12 (by decide)
  have h := u.ready.1
  exact ⟨h,by rw [←prepared];exact rotate h f (by decide)⟩

theorem deliver (u : Turn.Input (view (Rule30.run z r) 1) x y a n v)
    (c : Contact.Landed z w a r) : Combined z w r n v x y a := by
  obtain ⟨h,p⟩ := ready u c
  refine ⟨Turn.deliver u c,?_⟩
  intro k l i t
  have g := shows (start h) p l i t
  rw [←Ruler.add,←Ruler.add,focus,view,frame,
    show 12+(102+(42+12288*k))=156+12288*k by omega,←run_add,
    show (1:Int)+(201-199+↑i)+↑(156+12288*k:Nat)=first k+↑i by
      unfold first Turn.siteAt;omega] at g
  exact g

theorem actual (w : Row) (n : Nat) (v x y : Bool) :
    Combined (Turn.board w n v x y) w 1 n v x y (Turn.result x y) := by
  refine deliver ?_ (Turn.live w n v x y).land
  rw [show view (Rule30.run (Turn.board w n v x y) 1) 1=frame (Turn.board w n v x y) 1 by
    funext i;rw [view,frame,Int.add_comm,Int.natCast_one]]
  exact Turn.input w n v x y

theorem branch (w : Row) (n : Nat) (v x y d : Bool) :
    Combined (Turn.trial (Turn.board w n v x y) d) w 0 n v x y d := by
  refine deliver ?_ (Turn.branch w n v x y d).land
  have g := Turn.input w n v x y
  refine ⟨?_,g.2.east ?_⟩
  · intro i l
    have e := Turn.overwrite x y (Turn.result x y) d ⟨i,l⟩
    dsimp only at e
    rw [e,g.1 _ l,frame,Rule30.run,view,Turn.support]
    split
    · rw [if_pos (by omega)]
    rw [if_neg (by omega),show (4:Int)+↑i+↑(1:Nat)=1+(4+↑i) by omega]
  intro i l
  rw [Rule30.run,view,Turn.support,if_neg (by omega),frame,Int.add_comm,Int.natCast_one]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide
