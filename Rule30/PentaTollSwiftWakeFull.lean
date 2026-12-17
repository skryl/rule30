import Rule30.PentaTollSwiftWakeSplitReach

/-!
A full binary adder. The finite seed in increasing spatial order is
1ABCAAB1000000001. The six occurrences of A, B and C are literals.
At t=34+8n, the physical rays 27, 28, 29 contain carry, zero, sum.
The two outputs participate in the same next Rule 30 update.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split.Full
open Clock Carrier Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 1800000

def literal (a b c : Bool) (i : Nat) :=
  if i=0 ∨ i=7 ∨ i=16 then true
  else if i=1 ∨ i=4 ∨ i=5 then a
  else if i=2 ∨ i=6 then b
  else if i=3 then c else false

def start (a b c : Bool) := pack (literal a b c) 17

def seed (a b c : Bool) : Row :=
  fun i => if i<0 then false else (start a b c).testBit i.toNat

def carry (a b c : Bool) := (a && b) || ((a ^^ b) && c)
def sum (a b c : Bool) := a ^^ b ^^ c
def time (n : Nat) := 34+8*n

theorem finiteSeed (a b c : Bool) (i : Int) :
    seed a b c i=if i<0 ∨ 16<i then false else literal a b c i.toNat := by
  rw [seed,start,pack_bit]
  split
  · rw [if_pos (by omega)]
  split
  · rw [decide_eq_false (by omega)];rfl
  rw [decide_eq_true (by omega)];rfl

theorem root (a b c : Bool) : Root (seed a b c) := by
  constructor
  · intro i h;rw [seed,if_pos h]
  rw [finiteSeed,if_neg (by decide)]
  rfl

theorem prepared (a b c : Bool) : Prefix (seed a b c) (start a b c) := by
  intro j _
  rw [seed,if_neg (by omega),show (↑j:Int).toNat=j by omega]

theorem exact (a b c : Bool) (t : Nat) :
    Prefix (ray (seed a b c) t) (iterate (start a b c) t) :=
  follows (root a b c) (prepared a b c) t

theorem period (a b c : Bool) : Returns (seed a b c) 29 33 8 := by
  have e : ∀ a b c : Bool,iterate (start a b c) (33+8) % 2^30=
      iterate (start a b c) 33 % 2^30 := by decide +kernel
  have h := truncate (exact a b c (33+8))
  rw [e] at h
  exact matchPrefix ((root a b c).after _) ((root a b c).after _) h
    (truncate (exact a b c 33))

theorem initial (a b c : Bool) :
    let x := ray (seed a b c) 34
    x 27=carry a b c ∧ x 28=false ∧ x 29=sum a b c := by
  have checks : ∀ a b c : Bool,
      (iterate (start a b c) 34).testBit 27=carry a b c ∧
      (iterate (start a b c) 34).testBit 28=false ∧
      (iterate (start a b c) 34).testBit 29=sum a b c := by decide +kernel
  have h := checks a b c
  rw [exact _ _ _ _ 27 (by decide),exact _ _ _ _ 28 (by decide),
    exact _ _ _ _ 29 (by decide)] at h
  exact h

theorem output (a b c : Bool) (n : Nat) :
    let x := ray (seed a b c) (time n)
    x 27=carry a b c ∧ x 28=false ∧ x 29=sum a b c := by
  have e := ((period a b c).later (t:=34) (by decide)).times n
  dsimp only [time]
  rw [e 27 (by decide),e 28 (by decide),e 29 (by decide)]
  exact initial a b c

theorem arithmetic (a b c : Bool) (n : Nat) :
    let x := ray (seed a b c) (time n)
    (x 29).toNat+2*(x 27).toNat=a.toNat+b.toNat+c.toNat := by
  obtain ⟨u,_,v⟩ := output a b c n
  dsimp only
  rw [u,v]
  cases a <;> cases b <;> cases c <;> decide

theorem joined (a b c : Bool) (n : Nat) :
    ray (seed a b c) (time n+1) 29=(carry a b c ^^ sum a b c) := by
  obtain ⟨u,v,w⟩ := output a b c n
  rw [advance,show (29:Int)-2=27 by decide,show (29:Int)-1=28 by decide,u,v,w]
  rfl

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split.Full
