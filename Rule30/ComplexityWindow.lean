import Rule30.BobbinRelayRailTwentyThreeParallelFieldLiftCrop

/-!
A finite reverse history test for the 12-tick Q clock. The table
constructor is untrusted. Hashing only proposes a row to inspect.
Every successful membership test reads the full key in the table.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

namespace Field.Lift.Window
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

structure Hint where
  bins : Nat
  slots : Nat
  offsets : Nat
  values : Nat

/-- Read a fixed-width packed entry. Cutting out a block before the final
shift keeps kernel reduction from retaining thousands of very long suffixes. -/
def slot (data bits i : Nat) : Nat :=
  let step := bits*32
  let block := (data >>> (step*(i/32))) % (2^step)
  (block >>> (bits*(i%32))) % (2^bits)

def Hint.get (h : Hint) (x : Nat) :=
  let offset := slot h.offsets 16 (x % h.bins)
  slot h.values 12 ((x / h.bins + offset) % h.slots)

structure Keys where
  count : Nat
  data : Nat
  hint : Hint

def Keys.key (a : Keys) (i : Nat) := slot a.data 40 i

def Keys.has (a : Keys) (x : Nat) :=
  let j := a.hint.get x
  decide (j<a.count) && (a.key j == x)

def Keys.all (a : Keys) (f : Nat → Bool) := verify (fun i => f (a.key i)) 0 a.count

theorem Keys.test {u : Keys} {f : Nat → Bool} {x : Nat} (h : u.all f=true)
    (m : u.has x=true) : f x=true := by
  simp only [has,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at m
  exact m.2 ▸ entry (f:=fun i => f (u.key i)) h (Nat.zero_le _) (by
    rw [Nat.zero_add];exact m.1)

structure Data where
  blocked : Keys
  witness : Hint
  back : Keys
  rank : Hint
  front : Keys

namespace Data

def avoid (u : Data) (n w : Nat) :=
  let c := u.witness.get (32*w+n)
  let j := c/32
  let m := c%32
  decide (j+m≤n) && u.blocked.has (32*(w / 3^(n-(j+m)) % 3^m)+m)

def respects (u : Data) (x : Nat) := oneOf fun z =>
  backward (x%32) (x/32) z (u.avoid (x%32))

def Clean (u : Data) (a : Ray) :=
  ∀ (t n : Nat), n<32 → u.blocked.has (32*word a t n+n)=false

variable {u : Data} {a : Ray} {b : Bool} {d : Nat}

theorem initialClean (g : u.blocked.all Book.avoidStart=true) : u.Clean clock := by
  intro t n hn
  apply Bool.eq_false_iff.mpr
  intro z
  have p := Keys.test g z
  have r : (word clock (t%12) ((32*word clock t n+n)%32) !=
      (32*word clock t n+n)/32)=true :=
    entry (f:=fun j => word clock j ((32*word clock t n+n)%32) !=
      (32*word clock t n+n)/32) p (Nat.zero_le _) (by omega)
  rw [show (32*word clock t n+n)%32=n by omega,
    show (32*word clock t n+n)/32=word clock t n by omega,Book.shiftClock] at r
  simp at r

theorem notAvoid (h : u.Clean a) (t n : Nat) :
    u.avoid n (word a t n)=false := by
  let c := u.witness.get (32*word a t n+n)
  have l : c%32<32 := Nat.mod_lt _ (by decide)
  by_cases p : c/32+c%32≤n
  · have r := h (t+c/32) _ l
    rw [←slice a t n (c/32) (c%32) p] at r
    simp only [avoid,c] at r ⊢
    rw [r,Bool.and_false]
  simp only [avoid]
  exact Bool.and_eq_false_iff.mpr (Or.inl (decide_eq_false p))

theorem cleanMove (g : u.blocked.all u.respects=true) (p : Cycle (move a b) (d+1))
    (l : Legal a) (h : u.Clean a) : u.Clean (move a b) := by
  intro t n hn
  rw [←repeats p t,←Nat.add_assoc]
  apply Bool.eq_false_iff.mpr
  intro z
  have r := Keys.test g z
  generalize e : word (move a b) (t+d+1) n=x at r
  rw [respects,show (32*x+n)%32=n by omega,show (32*x+n)/32=x by omega,←e] at r
  have f := checked (t:=t+d) (b:=b) l (choose r (move a b (t+d)))
  rw [notAvoid h] at f
  contradiction

theorem pristine (g : u.blocked.all Book.avoidStart=true) (q : u.blocked.all u.respects=true)
    (x : Tape) (i : Nat) : u.Clean (ray x i) := by
  induction i with
  | zero => exact initialClean g
  | succ i ih =>
    obtain ⟨d,l,p⟩ := period x (i+1)
    cases d with
    | zero => omega
    | succ d => exact cleanMove q (b:=x i) p (legal _ _) ih

/-- Endpoint ranks use opposite directions, with distinguished caps 34 and 12. -/
def pre (u : Data) (x : Nat) := u.rank.get x % 64
def post (u : Data) (x : Nat) := u.rank.get x / 64

def admits (u : Data) (x : Nat) :=
  let i := x%3^21
  let j := x/3
  u.avoid 22 x ||
    (decide (min 34 (u.pre i+1) ≤ u.pre j) &&
     decide (min 12 (u.post j+1) ≤ u.post i) &&
     (decide (u.pre i < 34) || decide (u.post j < 12) || u.back.has x))

def checkBack (u : Data) (x : Nat) := oneOf fun z =>
  !u.back.has (digit z*3^21+x/3) || backward 22 x z u.admits

def opens (u : Data) (x : Nat) (b : Bool) :=
  let r := forward 22 x b
  !u.back.has r || u.front.has r

def checkFront (u : Data) (x : Nat) :=
  (last x == last (x/3^12)) && u.opens x false && u.opens x true

def start (tab : Keys) := verify (fun t => tab.has (word clock t 22)) 0 12

structure Valid (u : Data) : Prop where
  legalAtStart : u.blocked.all Book.avoidStart=true
  legalStep : u.blocked.all u.respects=true
  arrival : start u.back=true
  preimage : u.back.all u.checkBack=true
  launch : start u.front=true
  image : u.front.all u.checkFront=true

end Data
end Field.Lift.Window
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
