import Rule30.BobbinRelayRailTwinQuartetLine
import Rule30.BobbinRelayRailTwinQuartetSample

/-!
A full adder with a live carry. The operand bits are copied four and
six times respectively. The intermediate label exposes the sum bit
on a single ray and the remaining operations increase the pulse
count by that bit. Only the carry label survives into the next word.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Adder
open RingScan Carry Shadow.Control Counter Growth
open Op (swap turn merge carry)
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4500

def operands : Line.Word := [.pin .left,.ops [swap],.pin .left,.ops [swap],
  .pin .right,.pin .right,.pin .right]

def post : List Op := [turn,turn,turn,carry,carry,merge,swap,merge,turn,swap,turn,turn]
def word : Line.Word := operands ++ [.ops ([turn,turn,turn]++post)]
def window : Line.Word := operands ++ [.ops [turn,turn,turn]]

def sum (c a b : Bool) := c ^^ a ^^ b
def majority (c a b : Bool) := (c && a) || (a && b) || (c && b)

theorem arithmetic (c a b : Bool) :
    c.toNat+a.toNat+b.toNat=(sum c a b).toNat+2*(majority c a b).toNat := by
  cases c <;> cases a <;> cases b <;> rfl

theorem aligned : Line.Aligned word := by
  simp [Line.Aligned,word,operands]
  decide

theorem layout (a b : Bool) : Closure.Form (Line.make a b word) 17353 12975 :=
  Line.layout word a b

theorem sites :
    ([222,225,2908,2911].map (Line.pinout word)=List.replicate 4 .left) ∧
    ([5594,5597,8220,8223,10846,10849].map (Line.pinout word)=List.replicate 6 .right) := by
  exact ⟨rfl,rfl⟩

theorem update (c a b : Bool) :
    Line.turn a b word (input c false)=input (majority c a b) false ∧
    Line.plus a b word (input c false)=(sum c a b).toNat := by
  cases c <;> cases a <;> cases b <;> decide +kernel

theorem output (c a b : Bool) :
    Sample.even (Line.turn a b window (input c false))=sum c a b ∧
    Line.plus a b window (input c false)=0 := by
  cases c <;> cases a <;> cases b <;> decide +kernel

variable {x s : Tape} {n i : Nat} {a b c : Bool}

theorem step (h : AtLabel x n i (input c false)) (d : drop x n=Line.make a b word s) :
    AtLabel (steps x 12975) (n+17353) (i+(sum c a b).toNat) (input (majority c a b) false) ∧
    drop (steps x 12975) (n+17353)=s := by
  have e := Line.run word h d
  rw [(update _ _ _).1,(update _ _ _).2] at e
  exact e

theorem visible (h : AtLabel x n i (input c false)) (d : drop x n=Line.make a b word s) :
    steps x (10443+(15*i+13)) (n+13954)=sum c a b := by
  have e : drop x n=Line.make a b window (load post s) := d
  have k := (Line.run window h e).1
  rw [(output _ _ _).2,Nat.add_zero,show Line.width window=13955 from rfl,
    show n+13955=n+13954+1 from rfl] at k
  have q := (Sample.label k).1
  rw [(output _ _ _).1,←steps_add] at q
  exact q

abbrev Bits := Nat → Bool

def carryIn (u v : Bits) (c : Bool) : Bits
  | 0 => c
  | k+1 => majority (carryIn u v c k) (u k) (v k)

def result (u v : Bits) (c : Bool) (k : Nat) := sum (carryIn u v c k) (u k) (v k)

def value (u : Bits) : Nat → Nat
  | 0 => 0
  | k+1 => value u k+2^k*(u k).toNat

def tally (u : Bits) : Nat → Nat
  | 0 => 0
  | k+1 => tally u k+(u k).toNat

theorem binary (u v : Bits) (c : Bool) (k : Nat) :
    value u k+value v k+c.toNat=value (result u v c) k+2^k*(carryIn u v c k).toNat := by
  induction k with
  | zero => simp [value,carryIn]
  | succ k ih =>
    have t := congrArg (fun b=>2^k*b) (arithmetic (carryIn u v c k) (u k) (v k))
    simp only [Nat.mul_add,←Nat.mul_assoc] at t
    simp only [value,Nat.pow_succ,carryIn,result]
    omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Adder
