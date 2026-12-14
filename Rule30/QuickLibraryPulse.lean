import Rule30.QuickLibrarySteerWord
import Rule30.WatchTail

/-!
An eleven-tick stationary instruction. Bits in the two leftmost
instruction rays isolate the following program from every possible
datum. Eight commands can share a continuation without re-encoding
the data or inspecting a future state.
-/
namespace Rule30.Quick.Seven.Library.Pulse
open Packet Plan.Packed
open Watched.Control (Pair Rail pairs)
open Steer.Motor (Above)

/-- The two arguments of load name the new control and data bits. -/
inductive Op where
  | hold
  | check
  | set (b : Bool)
  | load (b d : Bool)
  deriving DecidableEq, Repr

def Op.code : Op → Nat
  | .hold => 0x2a8
  | .check => 0x2a9
  | .set true => 0x2aa
  | .set false => 0x2ab
  | .load true true => 0x554
  | .load false true => 0x555
  | .load false false => 0x556
  | .load true false => 0x557

def Op.next (o : Op) (w : Nat) := evolve (join 1 11 o.code w) 11

/-- A pair on the two rays starting at −11 and −10. -/
def Op.pair (o : Op) (t : Nat) : Pair :=
  ((evolve o.code t).testBit 0,(evolve o.code t).testBit 1)

def Issued (x : Row) (o : Op) := Has x (-11) 11 o.code

variable {x : Row} {o : Op} {w t : Nat} {p : Rail}

set_option maxHeartbeats 1200000 in
private theorem guards (o : Op) : ∀ k : Fin 11, Steer.Cone.test 11 o.code k.val 2=true := by
  cases o with
  | hold | check => decide +kernel
  | set b => cases b <;> decide +kernel
  | load b d => cases b <;> cases d <;> decide +kernel

theorem Issued.shield (h : Issued x o) (lt : t<11) :
    (run x t (-11+↑t),run x t (-10+↑t))=o.pair t := by
  have known := Steer.Cone.sound h (guards o ⟨t,lt⟩)
  have a := known 0 (by decide)
  have b := known 1 (by decide)
  rw [show (-11:Int)+↑t+↑(0:Nat)= -11+↑t by omega] at a
  rw [show (-11:Int)+↑t+↑(1:Nat)= -10+↑t by omega] at b
  rw [Op.pair,a,b]

theorem Issued.word (h : Issued x o) (d : Above x 0 w) :
    Above (run x 11) 0 (o.next w) :=
  (Above.prepend h d).after 11

/-- A right-to-left solve for the previous left rays. -/
def pull (p : Rail) (q : Pair) : Rail := fun i => (pairs p q (i+1)).1

def Op.wind (o : Op) (p : Rail) : Nat → Rail
  | 0 => p
  | n+1 => pull (o.wind p n) (o.pair (10-n))

def Op.emit (o : Op) (p : Rail) : Rail := fun i =>
  if i<11 then o.code.testBit (10-i) else o.wind p 11 (i-11)

def Left (x : Row) (j : Int) (p : Rail) := ∀ i : Nat, x (j-1-↑i)=p i

theorem Left.next {q : Pair} {j : Int} (h : Left x j (pull p q))
    (edge : (x j,x (j+1))=q) : Left (step x) (j+1) p := by
  have allPairs : ∀ i : Nat, (x (j-↑i),x (j-↑i+1))=pairs p q i := by
    intro i
    induction i with
    | zero => simpa [pairs] using edge
    | succ i ih =>
      have a := congrArg Prod.fst ih
      rw [show j-↑(i+1:Nat)=j-1-↑i by omega,
        show j-1-↑i+1=j-↑i by omega,h,show x (j-↑i)=_ from a]
      rfl
  intro i
  have a := congrArg Prod.fst (allPairs i)
  have b := congrArg Prod.snd (allPairs i)
  simp only at a b
  rw [step,show j+1-1-↑i=j-↑i by omega,show j-↑i-1=j-1-↑i by omega,h,a,b]
  simp [pull,pairs,Watched.Control.push,localRule,Bool.xor_assoc]

theorem Left.issued (h : Left x 0 (o.emit p)) : Issued x o := by
  intro k hk
  have e := h (10-k)
  rw [Op.emit,if_pos (by omega),show 10-(10-k)=k by omega,
    show (0:Int)-1-↑(10-k)= -11+↑k by omega] at e
  exact e.symm

theorem Left.clock (h : Left x 0 (o.emit p)) (le : t≤11) :
    Left (run x t) (-11+↑t) (o.wind p (11-t)) := by
  induction t with
  | zero =>
    intro i
    have e := h (i+11)
    rw [Op.emit,if_neg (by omega),Nat.add_sub_cancel,
      show (0:Int)-1-↑(i+11:Nat)= -11+↑(0:Nat)-1-↑i by omega] at e
    exact e
  | succ t ih =>
    have q := ih (by omega)
    rw [show 11-t=10-t+1 by omega,Op.wind,show 10-(10-t)=t by omega] at q
    have e := h.issued.shield (t:=t) (by omega)
    rw [show (-10:Int)+↑t= -11+↑t+1 by omega] at e
    rw [show 11-(t+1)=10-t by omega,show (-11:Int)+↑(t+1:Nat)= -11+↑t+1 by omega]
    exact q.next e

def seed (p : Rail) (w : Nat) : Row := fun i =>
  if i<0 then p (-1-i).toNat else w.testBit i.toNat

theorem seed_left (p : Rail) (w : Nat) : Left (seed p w) 0 p := by
  intro i
  rw [seed,if_pos (by omega),show (-1-((0:Int)-1-↑i)).toNat=i by omega]

theorem seed_data (p : Rail) (w : Nat) : Above (seed p w) 0 w := by
  intro i
  rw [seed,if_neg (by omega),show ((0:Int)+↑i).toNat=i by omega]

theorem whole (h : Left x 0 p) (d : Above x 0 w) : x=seed p w := by
  funext i
  by_cases e : i<0
  · rw [seed,if_pos e,←h,show (0:Int)-1-↑(-1-i).toNat=i by omega]
  rw [seed,if_neg e,←d,show (0:Int)+↑i.toNat=i by omega]

/-- The whole remaining program, the control and every memory cell
return to their ordinary physical locations after the instruction. -/
theorem execute (o : Op) (p : Rail) (w : Nat) :
    run (seed (o.emit p) w) 11=seed p (o.next w) := by
  have h := seed_left (o.emit p) w
  exact whole (h.clock (t:=11) (by decide)) (h.issued.word (seed_data _ _))

end Rule30.Quick.Seven.Library.Pulse
