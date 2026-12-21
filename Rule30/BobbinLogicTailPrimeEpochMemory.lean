import Rule30.BobbinLogicTailPrimeEpochPair

/-!
The terminal's first differing trit performs a one-site write in an
arbitrary register. Each earlier 24-tick visit stored the high branch.
The entire exposed register at the final write is an actual row prefix.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

variable {x y s : Tape} {n i j k : Nat} {a : Trace} {b : Bool}

def front (b : Bool) := (tail b).take 8
def age (i : Nat) (s : Tape) := fillTrace (Twin.train clock.reverse [] i) s
def stored (i : Nat) (b : Bool) (s : Tape) := fillTrace (front b).reverse (age i s)

theorem change (i : Nat) (s : Tape) (j : Nat) :
    stored i true s j=(stored i false s j ^^ decide (j=0)) := by
  let u := fillTrace (digits "2002020").reverse (age i s)
  change fill cold u j=(fill warm u j ^^ decide (j=0))
  match j with
  | 0 => cases q : u 0 <;> simp [fill,q,Carry.opened,warm,cold]
  | 1 => simp [fill,Carry.bit,warm,cold]
  | j+2 => simp [fill]

theorem step (i : Nat) (s : Tape) :
    age (i+1) s=fillTrace clock.reverse (age i s) := by
  rw [age,Twin.train,fill_append]
  rfl

theorem contact (h : Future x n (line clock i a)) :
    drop (steps x (24*i)) n=age i (drop x n) := by
  have p := (Live.split h).1
  rw [At,Twin.train_len,List.length_reverse,List.length_nil,Nat.add_zero] at p
  rw [Repeat.before]
  exact congrArg (fillTrace · (drop x n)) p

theorem write (h : Future x n (line clock i (tail b))) :
    drop (steps x (24*i+8)) n=stored i b (drop x n) := by
  have f : Future (steps x (24*i)) n (tail b) := release h
  rw [show tail b=front b++(tail b).drop 8 from (List.take_append_drop _ _).symm] at f
  have p := (divide f).1
  rw [Future,show (front b).length=8 by cases b <;> rfl] at p
  rw [steps_add,Repeat.before,p,contact h,stored]

theorem idle (h : Future x n (line clock i a)) (u : j<i) :
    drop (steps x (24*j+8)) n=stored j true (drop x n) := by
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt u)
  rw [show i=j+(r+1) by omega,more,Epoch.succ] at h
  have f := release h
  change Future (steps x (24*j)) n (clock++_) at f
  have v := (divide f).1
  rw [show clock=front true++digits "0202120121212220" by rfl] at v
  have p := (divide v).1
  rw [Future,show (front true).length=8 by rfl] at p
  rw [steps_add,Repeat.before,p,contact h,stored]

theorem program (hn : 2≤n) (q : Running x n (2*i+b.toNat) false)
    (d : drop x n=load s) :
    (∀j<i, drop (steps x (7+(24*j+8))) (n+14)=stored j true s) ∧
    drop (steps x (7+(24*i+8))) (n+14)=stored i b s := by
  obtain ⟨h,p⟩ := run hn q d
  constructor
  · intro j hj
    rw [steps_add,idle h hj,p]
  rw [steps_add,write h,p]

end Field.Pair.Prime.Epoch.Half.Memory
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
