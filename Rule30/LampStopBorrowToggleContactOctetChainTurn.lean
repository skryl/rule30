import Rule30.LampStopBorrowToggleContactOctetChainLive
import Rule30.LampStopBorrowToggleContactOctetEndless

/-!
A three-register trajectory from the two adjacent literal inputs.
The same generated NOR controls a fixed stationary program. The
right pad train may continue indefinitely with a 20-site period.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain
open Ruler (frame)
open Packet (Has evolve)
open LampStop.Borrow.Toggle
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 8400

def begin (x y a : Bool) : Reg :=
  let u : Acc :=
    if a then (if y then (if x then 2 else 0) else 1)
    else if x ^^ y then 3 else 2
  ⟨Turn.register x y a,initial x y a,u⟩
def inlet (x y a : Bool) := Plan.Packed.join 1 4 4 (Turn.word x y a)
def spin (w : Nat) : Nat → Nat
  | 0 => w%2^57
  | k+1 => evolve (Plan.Packed.join 1 57 (spin w k) (clock k)) 1 % (2^57)

theorem prepared : ∀ x y a : Bool,
    spin (evolve (inlet x y a) 12) 102=(begin x y a).seed (!x) (!a) := by decide +kernel

def sequence (x y a : Bool) (k : Nat) := go (!x) (!a) (begin x y a) k
def expected (n k : Nat) (v x y a : Bool) :=
  (sequence x y a k).bits (Turn.signal x v n k) (!a)
def first (k : Nat) := Turn.siteAt k-4

variable {z w : Row} {x y a d v : Bool} {n k r : Nat}

private theorem rotate {u : Nat} (h : At z 201 n v) (p : Has z 0 57 u) (l : k≤102) :
    Has (frame z k) 0 57 (spin u k) := by
  induction k with
  | zero =>
    rw [spin,Ruler.origin]
    intro m e
    rw [Nat.testBit_mod_two_pow]
    simp only [e,decide_true,Bool.true_and]
    exact p m e
  | succ k ih =>
    have g := (ih (by omega)).append (m:=2) (b:=clock k) (h.drive (by unfold poll;omega))
    have q := Dial.advance (b:=57) g 1 (by decide)
    rw [←Ruler.add] at q
    intro m e
    rw [spin,Nat.testBit_mod_two_pow]
    simp only [e,decide_true,Bool.true_and]
    exact q m e

theorem ready (u : Turn.Input (view (Rule30.run z r) 1) x y a n v)
    (c : Contact.Landed z w a r) :
    let p := frame (view (Rule30.run z r) 1) 12
    At p 201 (128*n) v ∧
      Has (frame p 102) 0 57 ((begin x y a).seed (!x) (!a)) := by
  have b : Has (view (Rule30.run z r) 1) 0 4 4 := by
    intro i l
    rw [view,c.west _ (by omega)]
    have g := Contact.packed w (121+i) (by omega)
    rw [show (-120:Int)+↑(121+i:Nat)=1+(0+↑i) by omega] at g
    rw [g]
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> rfl
  have e : Has (view (Rule30.run z r) 1) 0 201 (inlet x y a) := b.append (m:=197) u.1
  have f := Dial.advance (b:=57) e 12 (by decide)
  have h := u.ready.1
  exact ⟨h,by rw [←prepared];exact rotate h f (by decide)⟩

theorem deliver (u : Turn.Input (view (Rule30.run z r) 1) x y a n v)
    (c : Contact.Landed z w a r) (l : k≤n) :
    Has (Rule30.run z (Turn.tick r k)) (first k) 9 (expected n k v x y a) := by
  obtain ⟨h,p⟩ := ready u c
  intro i t
  have g := shows (start h) p l i t
  rw [←Ruler.add,←Ruler.add,focus,view,frame,
    show 12+(102+(42+12288*k))=156+12288*k by omega,←run_add,
    show (1:Int)+(201-201+↑i)+↑(156+12288*k:Nat)=first k+↑i by
      unfold first Turn.siteAt;omega] at g
  exact g

theorem actual (w : Row) (n : Nat) (v x y : Bool) (l : k≤n) :
    Has (Rule30.run (Turn.board w n v x y) (Turn.tick 1 k)) (first k) 9
      (expected n k v x y (Turn.result x y)) := by
  refine deliver ?_ (Turn.live w n v x y).land l
  rw [show view (Rule30.run (Turn.board w n v x y) 1) 1=frame (Turn.board w n v x y) 1 by
    funext i;rw [view,frame,Int.add_comm,Int.natCast_one]]
  exact Turn.input w n v x y

def state (x y : Bool) (k : Nat) := sequence x y (Turn.result x y) k

theorem trajectory (w : Row) (x y : Bool) (k : Nat) :
    Has (Rule30.run (Endless.board w x y) (Turn.tick 1 k)) (first k) 9
      ((state x y k).bits (!x) (x || y)) := by
  let n := 2*k+2
  have e := actual w n false x y (k:=k) (by unfold n;omega)
  rw [expected,Turn.signal,Stride.output,decide_eq_false (by unfold n;omega : k≠n),
    Bool.false_and,Bool.xor_false,show (!(Turn.result x y))=(x || y) by simp [Turn.result]] at e
  intro i l
  rw [Endless.imitate w x y n _ _ (by
    unfold n first Turn.tick Turn.siteAt Endless.edge Turn.pads;omega)]
  exact e i l

theorem simultaneous (x y : Bool) :
    let z := Endless.board (Contact.program [.read]) x y
    Rule30.run z 1 7=Turn.result x y ∧
    (∀t,Probe.detector.fires (Rule30.run z t) ↔ t=194 ∧ Turn.result x y=true) ∧
    ∀k,Has (Rule30.run z (Turn.tick 1 k)) (first k) 9 ((state x y k).bits (!x) (x || y)) :=
  ⟨(Endless.launch _ _ _).data,Guard.one (Endless.launch _ _ _),trajectory _ _ _⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain
