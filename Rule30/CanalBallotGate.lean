import Rule30.WatchHeadCanalPollClock

/-!
Two independently editable data cells on the natural Canal field.
The output passes through two generated cells before becoming a
canonical packet. No clock, tape or other carrier is added to the field.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Gate

open Poll (sea post)
set_option Elab.async false
set_option maxRecDepth 6144
set_option maxHeartbeats 6000000

def board (d : Int) (a b : Bool) : Row := fun i =>
  if i=d+52 then a else if i=d+54 then b else sea d 11 i

def switch (x : Row) (j : Int) (u : Bool) : Row := fun i => x i ^^ (decide (i=j) && u)

theorem ordinary (x : Row) (j : Int) : switch x j false=x := by
  funext i
  simp [switch]

theorem inputs (d : Int) (a b : Bool) : (board d a b (d+52),board d a b (d+54))=(a,b) := by
  simp [board]

theorem bare (d : Int) : board d false false=sea d 11 := by
  funext i
  have e : (ground 11 481,ground 11 479)=(false,false) := by decide +kernel
  simp only [Prod.mk.injEq] at e
  rw [board]
  split
  · subst i;rw [sea,show ((d-(d+52))%533).toNat=481 by omega,e.1]
  split
  · subst i;rw [sea,show ((d-(d+54))%533).toNat=479 by omega,e.2]
  rfl

def result (a b u v : Bool) := ((!a && b) ^^ u) ^^ v

def stock : Nat :=
  0x7b9a381e908475a6117ce74a5d9d839cbde2726273c21bcfdbce3394382439ae7b263f2751c4fda0fcad37825883d2e863e6e22f16

def word (a b : Bool) := stock ^^^ (a.toNat <<< 51) ^^^ (b.toNat <<< 53)

def alter (z j : Nat) (u : Bool) := z ^^^ (u.toNat <<< j)

def advance : Nat → Nat → Nat → Nat
  | 0,_,z => z
  | k+1,t,z => advance k (t+1) (Watched.tick (clock t) z)

def front (a b : Bool) := advance 63 11 (word a b)
def middle (a b u : Bool) := advance 23 74 (alter (front a b) 49 u)
def tail (a b u v : Bool) := alter (middle a b u) 43 v

def toward (k t z r : Nat) := inspect (fun _ w => w==r) k t z

theorem first : ∀ a b : Bool,
    toward 63 11 (word a b) (front a b)=true ∧
    front a b % 2^49 = 0x713f683f2b4d ∧
    (front a b).testBit 49=(!a && b) := by decide +kernel

theorem second : ∀ a b u : Bool,
    toward 23 74 (alter (front a b) 49 u) (middle a b u)=true ∧
    middle a b u % 2^43 = 0xde7ede719c ∧
    (middle a b u).testBit 43= ((!a && b) ^^ u) := by decide +kernel

theorem finalCheck : ∀ a b u v : Bool,
    (if result a b u v then inspect sends 135 97 (tail a b u v)
    else if a || b || u || v then inspect sleeps 326 97 (tail a b u v)
    else true)=true := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Gate
