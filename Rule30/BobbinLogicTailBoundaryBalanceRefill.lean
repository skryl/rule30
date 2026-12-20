import Rule30.BobbinLogicTailBoundaryBalanceKeys

/-! An explicit recharge interface. There are two measurement keys and
six recharge keys per command. The last six are chosen by the zero flag.
The theorem assumes those records are supplied, without asserting a live
selector for them. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.MeterPort.Balance
open Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair
open Relay.Shadow.Control (drop)
open RingScan (steps steps_add)
set_option Elab.async false
set_option maxHeartbeats 2000000

def plus (r : Bool) (k : Nat) : Meter.Key := ⟨r,fun _ => if k=0 then 1 else 2⟩
def train : Nat → Nat → RingScan.Tape → RingScan.Tape
  | 0,_,s => s
  | n+1,k,s => (plus false k).load ((plus true (k-1)).load (train n (k-2) s))

theorem raisePair (i k : Nat) (p : Bits) :
    let a := plus false k
    let b := plus true (k-1)
    a.ok p i ∧ b.ok (a.move p) (a.update p i) ∧
    b.update (a.move p) (a.update p i)=i+min 2 k ∧ b.move (a.move p)=p := by
  have e : (plus true (k-1)).move ((plus false k).move p)=p := by
    obtain ⟨b,h⟩ := p
    cases b <;> cases h <;> rfl
  refine ⟨?_,?_,?_,e⟩ <;>
    simp only [Meter.Key.ok,Meter.Key.update,plus] <;>
    split <;> try split
  all_goals simp <;> omega

theorem train_ok {x u : RingScan.Tape} {n i : Nat} {p : Bits} (r k : Nat)
    (hn : 2≤n) (h : Meter.State x n i p) (l : k≤2*r)
    (d : drop x n=train r k u) :
    Meter.State (steps x (2424*r)) (n+3708*r) (i+k) p ∧
    drop (steps x (2424*r)) (n+3708*r)=u := by
  induction r generalizing k x n i with
  | zero =>
    have : k=0 := by omega
    subst k
    exact ⟨h,d⟩
  | succ r ih =>
    obtain ⟨a,b,f,g⟩ := raisePair i k p
    rw [train] at d
    obtain ⟨_,t,v⟩ := (plus false k).tick hn h d a
    obtain ⟨_,m,z⟩ := (plus true (k-1)).tick (by omega) t v b
    rw [f,g,←steps_add,Nat.add_assoc] at m
    rw [←steps_add,Nat.add_assoc] at z
    have q := ih (k-2) (by omega) m (by omega) z
    rw [←steps_add,Nat.add_assoc n,show i+min 2 k+(k-2)=i+k by omega] at q
    rw [Nat.mul_succ,Nat.mul_succ,Nat.add_comm _ 2424,Nat.add_comm _ 3708]
    exact q

def reserve (i : PC) (z : Bool) := if z then capacity (i+1) else 0
def bank (i : PC) (z : Bool) (s : RingScan.Tape) := train 3 (reserve i z) s

def strobe (x : RingScan.Tape) (n : Nat) : Bool := steps x 2439 (n+3718)

def Covers (x : RingScan.Tape) (n : Nat) (i : PC) (p : Digit) (b : Bool)
    (s : RingScan.Tape) :=
  drop x n=word i p b (bank i (strobe x n) s)

theorem refill {x u : RingScan.Tape} {n : Nat} {i : PC} {s : Token} {b : Bool}
    (hn : 2≤n) (l : Live i s) (a : Meter.State x n s.count (pair s))
    (d : Covers x n i s.pos b u) :
    let r := move i s b
    let t := if r.count=0 then full (i+1) r.pos else r
    Meter.State (steps x 9696) (n+14832) t.count (pair t) ∧
    drop (steps x 9696) (n+14832)=u ∧
    strobe x n=decide (r.count=0) := by
  let r := move i s b
  let k := reserve i (strobe x n)
  have dest : drop (steps x 2424) (n+3708)=train 3 k u := by
    obtain ⟨p,q,_,_⟩ := keys i s b l.1
    obtain ⟨_,m,z⟩ := (lead i s.pos b).tick hn a
      (s:=(back i b).load (train 3 k u)) d p
    obtain ⟨_,_,e⟩ := (back i b).tick (by omega) m z q
    rw [←steps_add,Nat.add_assoc] at e
    exact e
  have o : Meter.Open (steps x 2424) (n+3708) := by
    rw [train] at dest
    exact (plus false k).open dest
  obtain ⟨h,_,v⟩ := physical (u:=train 3 k u) hn l.1 a d o
  have t : k≤2*3 := by
    have f : ∀j : PC,capacity j≤6 := by decide
    unfold k reserve
    split
    · exact f _
    · decide
  obtain ⟨q,z⟩ := train_ok 3 k (by omega) h t dest
  rw [←steps_add,Nat.add_assoc] at q z
  change strobe x n=decide (r.count=0) at v
  refine ⟨?_,z,v⟩
  by_cases e : r.count=0
  · have f : k=capacity (i+1) := by simp [k,reserve,v,e]
    have g := exhausted l e
    change (move i s b).count=0 at e
    rw [e,f,Nat.zero_add] at q
    rw [if_pos e]
    unfold pair at q
    rw [g] at q
    exact q
  · have f : k=0 := by simp [k,reserve,v,e]
    rw [f] at q
    rw [if_neg e]
    exact q

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.MeterPort.Balance
