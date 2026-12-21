import Rule30.BobbinRelayRailTwinQuartetClosureRun

/-!
Finite schedules of positive operands and ordinary operations. At phase
six each raw input ray inside a schedule is a constant or one of the
two operand bits. Both proofs allow an arbitrary prepared continuation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Line
open RingScan Carry Shadow.Control Counter Growth
open Closure (Form)
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800

inductive Contact where
  | fixed (v : Bool)
  | left
  | right
  deriving DecidableEq, Repr

def Contact.read (a b : Bool) : Contact → Bool
  | .fixed v => v
  | .left => a
  | .right => b

inductive Block where
  | pin (v : Contact)
  | ops (q : List Op)
  deriving DecidableEq, Repr

def Block.width : Block → Nat
  | .pin _ => 2626
  | .ops q => span q

def Block.time : Block → Nat
  | .pin _ => 1965
  | .ops q => ticks q

def Block.make (a b : Bool) : Block → Tape → Tape
  | .pin v => Closure.bit (v.read a b)
  | .ops q => load q

def Block.turn (a b : Bool) : Block → Label → Label
  | .pin v => Positive.act (v.read a b)
  | .ops q => label q

def Block.plus : Block → Label → Nat
  | .pin _ => fun _=>0
  | .ops q => raise q

def Block.pinout (i : Nat) : Block → Contact
  | .pin v => if i=222 ∨ i=225 then v else .fixed (Positive.block false (fun _=>false) i)
  | .ops q => .fixed (Stream.deck (Stream.prepend q Positive.Slot.idle) 0 6 i)

variable {x s : Tape} {n i r : Nat} {j : Label} {a b : Bool}

theorem Block.layout (g : Block) (a b : Bool) : Form (g.make a b) g.width g.time := by
  cases g with
  | pin v => exact Form.bit _
  | ops q => exact Form.ops q

theorem Block.raw (g : Block) (e : r%15=6) (l : i<g.width) (a b : Bool) (s : Tape) :
    Closure.prepare r (g.make a b s) i=(g.pinout i).read a b := by
  rw [(g.layout a b).replace r s (Stream.deck Positive.Slot.idle 0 0), Rec.concat, if_pos l]
  cases g with
  | pin v =>
    rw [make]
    change Closure.prepare r ((Positive.front (v.read a b)).slot (Positive.back.slot (load Positive.last (Stream.deck Positive.Slot.idle 0 0)))) i=_
    rw [←Positive.Slot.logical]
    rw [Closure.stock,e,Positive.Slot.stage _ _ _ l, pinout]
    split <;> rfl
  | ops q =>
    rw [make,←Stream.preload,Closure.stock,e]
    rfl

theorem Block.use (g : Block) (h : AtLabel x n i j) (d : drop x n=g.make a b s) :
    AtLabel (steps x g.time) (n+g.width) (i+g.plus j) (g.turn a b j) ∧
    drop (steps x g.time) (n+g.width)=s := by
  cases g with
  | pin v => exact Positive.openSlot (b:=v.read a b) h d
  | ops q => exact execute q h d

abbrev Word := List Block

def width : Word → Nat
  | [] => 0
  | g::p => g.width+width p

def time : Word → Nat
  | [] => 0
  | g::p => g.time+time p

def make (a b : Bool) : Word → Tape → Tape
  | [] => id
  | g::p => fun s=>g.make a b (make a b p s)

def turn (a b : Bool) : Word → Label → Label
  | [] => id
  | g::p => fun j=>turn a b p (g.turn a b j)

def plus (a b : Bool) : Word → Label → Nat
  | [] => fun _=>0
  | g::p => fun j=>g.plus j+plus a b p (g.turn a b j)

def pinout : Word → Nat → Contact
  | [],_ => .fixed false
  | g::p,k => if k<g.width then g.pinout k else pinout p (k-g.width)

def Aligned (p : Word) := ∀g∈p,g.time%15=0

theorem layout (p : Word) (a b : Bool) : Form (make a b p) (width p) (time p) := by
  induction p with
  | nil => exact Form.blank
  | cons g p ih => exact (g.layout a b).append ih

theorem raw (p : Word) (h : Aligned p) (e : r%15=6) (l : i<width p) (a b : Bool) (s : Tape) :
    Closure.prepare r (make a b p s) i=(pinout p i).read a b := by
  induction p generalizing r i with
  | nil => exact False.elim (Nat.not_lt_zero _ l)
  | cons g p ih =>
    rw [make,pinout]
    split
    · exact g.raw e (by assumption) a b _
    have t := h g List.mem_cons_self
    rw [(g.layout a b).replace r _ (fun _=>false),Rec.concat,if_neg (by assumption)]
    rw [width] at l
    exact ih (fun y hy=>h y (List.mem_cons_of_mem _ hy)) (by omega) (by omega)

theorem run (p : Word) (h : AtLabel x n i j) (d : drop x n=make a b p s) :
    AtLabel (steps x (time p)) (n+width p) (i+plus a b p j) (turn a b p j) ∧
    drop (steps x (time p)) (n+width p)=s := by
  induction p generalizing x n i j with
  | nil => exact ⟨h,d⟩
  | cons g p ih =>
    rw [make] at d
    obtain ⟨m,w⟩ := g.use h d
    rw [time,width,turn,plus,steps_add,←Nat.add_assoc,←Nat.add_assoc i]
    exact ih m w

theorem append (p q : Word) (a b : Bool) (j : Label) :
    width (p++q)=width p+width q ∧ time (p++q)=time p+time q ∧
    turn a b (p++q) j=turn a b q (turn a b p j) ∧
    plus a b (p++q) j=plus a b p j+plus a b q (turn a b p j) := by
  induction p generalizing j with
  | nil => simp [width,time,turn,plus]
  | cons g p ih =>
    obtain ⟨f,u,t,z⟩ := ih (g.turn a b j)
    simp only [List.cons_append,width,time,turn,plus,f,u,t,z,Nat.add_assoc,and_self]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Line
