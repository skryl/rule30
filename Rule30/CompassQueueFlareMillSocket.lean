import Rule30.CompassQueueFlareMillGateCode

/-!
The same pair of live inputs can request either exclusive or inclusive
disjunction. Both are written against an untouched stretch of Mill's
protected periodic background. A single later cell controls the entire
outgoing signal, including when both inputs were low.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill.Socket
open Center.Reverse (word)
open Packet (Has evolve)
set_option Elab.async false

def choose (m : Nat) := decide (m%5≤1)
def test (z a b : Bool) := if z then a ^^ b else a || b
def output (z a b c : Bool) := test z a b ^^ c
def off (z : Bool) : Int := if z then 15 else 17
def lhs (k : Nat) (z : Bool) := base k+off z
def rhs (k : Nat) := base k+16
def pinAt (k : Nat) := base k+11

def Open (x : Row) (k : Nat) := Base x (base k+43) 90
def load (x : Row) (k : Nat) (z a b : Bool) : Row := fun j =>
  if j=lhs k z then !a else if j=rhs k then !b else x j
def change (x : Row) (k : Nat) (c : Bool) :=
  if c then Copy.flip (run x 15) (pinAt k) else run x 15

def packet (z a b : Bool) :=
  0x313a3bdf23c1cdcca43cbe71 - (if z then 2^66 else 2^68)*a.toNat - 2^67*b.toNat
def amended (z a b c : Bool) :=
  evolve (packet z a b) 15 ^^^ (2^47*c.toNat)
def signal (z a b c : Bool) := evolve (amended z a b c) 18

variable {x : Row} {k n m t : Nat} {z a b c : Bool}

theorem language (m : Nat) (a b : Bool) :
    Two.ends (Two.endpoints m a b) ↔ test (choose m) a b=true := by
  by_cases e : m%5≤1
  · rw [Two.xor m (by omega),choose,decide_eq_true e]
    cases a <;> cases b <;> decide
  rw [choose,decide_eq_false e]
  cases a <;> cases b
  · rw [Two.lowLow]
    exact iff_of_false (fun ⟨t,h⟩ => quiet _ t h) (by decide)
  · rw [Two.lowHigh]
    exact iff_of_true ((Mill.language (by omega : m+2≤m+2+1)).mpr (Nat.le_refl _)) (by decide)
  · rw [Two.highLow]
    exact iff_of_true ((Mill.language (by omega : 0≤m+2+1)).mpr (Nat.zero_le _)) (by decide)
  exact iff_of_true ((Two.classification m).mpr (by omega)) (by decide)

theorem independent (x : Row) (k : Nat) (z a b : Bool) :
    load x k z (!a) b=Copy.flip (load x k z a b) (lhs k z) ∧
    load x k z a (!b)=Copy.flip (load x k z a b) (rhs k) := by
  have e : lhs k z≠rhs k := by cases z <;> unfold lhs rhs off <;> simp <;> omega
  constructor <;> funext j
  all_goals
    by_cases l : j=lhs k z
    · subst j;simp [Copy.flip,load,e]
    by_cases r : j=rhs k
    · subst j;simp [Copy.flip,load,Ne.symm e]
    simp [Copy.flip,load,l,r]

theorem Open.unchanged (h : Open x k) (z : Bool) : load x k z false false=x := by
  have l : x (lhs k z)=true := by
    rw [h _ (by cases z <;> unfold lhs off <;> simp)]
    cases z
    · rw [same (j:=64) (by unfold lhs off;simp;omega)];decide
    rw [same (j:=62) (by unfold lhs off;simp;omega)];decide
  have r : x (rhs k)=true := by
    rw [h _ (by unfold rhs;omega),same (j:=63) (by unfold rhs;omega)];decide
  funext j
  rw [load]
  split
  · subst j;exact l.symm
  split
  · subst j;exact r.symm
  rfl

theorem Open.west (h : Open x k) (z a b : Bool) : Base (load x k z a b) (base k+15) 62 := by
  intro j l
  have e : j≠lhs k z := by cases z <;> unfold lhs off <;> simp <;> omega
  rw [load,if_neg e,if_neg (by unfold rhs;omega),h _ (by omega)]
  congr 1;omega

private theorem low : ∀ i : Fin 94,
    (0x313a3bdf23c1cdcca43cbe71:Nat).testBit i.val=bit (-4+↑i.val) := by decide +kernel

set_option maxHeartbeats 1000000 in
private theorem bits : ∀ z a b : Bool,∀ i : Fin 94,
    (packet z a b).testBit i.val=
      if (i.val:Int)=51+off z then !a else if i.val=67 then !b
      else (0x313a3bdf23c1cdcca43cbe71:Nat).testBit i.val := by decide +kernel

theorem Open.packet (h : Open x k) (z a b : Bool) :
    Has (load x k z a b) (base k-51) 94 (Socket.packet z a b) := by
  intro i l
  have w := bits z a b ⟨i,l⟩
  dsimp only at w
  simp only [load,lhs,rhs,show base k-51+↑i=base k+off z ↔ (i:Int)=51+off z by omega,
    show base k-51+↑i=base k+16 ↔ i=67 by omega,h _ (show base k-51+↑i<base k+43 by omega),
    show 90+(base k-51+↑i-(base k+43))= -4+↑i by omega]
  rw [w]
  have y := low ⟨i,l⟩
  dsimp only at y
  rw [y]

theorem Open.raw (h : Open x k) (z a b : Bool) :
    run (load x k z a b) 15 (pinAt k)=(!test z a b) := by
  have g := ((h.packet z a b).after 15 (m:=64) (by decide)) 47 (by decide)
  rw [show base k-51+↑(15:Nat)+↑(47:Nat)=pinAt k by unfold pinAt;omega] at g
  rw [←g]
  cases z <;> cases a <;> cases b <;> decide +kernel

theorem Open.before (h : Open x k) (z a b c : Bool) :
    Base (change (load x k z a b) k c) (base k) 60 := by
  intro j l
  have u := Cut.baseRun (h.west z a b) 15 j (by omega)
  rw [change]
  split
  · rw [Copy.flip,if_neg (by unfold pinAt;omega),u]
    exact same (by omega)
  rw [u]
  exact same (by omega)

theorem Open.amended (h : Open x k) (z a b c : Bool) :
    Has (change (load x k z a b) k c) (base k-36) 64 (Socket.amended z a b c) := by
  intro i l
  have u := ((h.packet z a b).after 15 (m:=64) (by decide)) i l
  rw [show base k-51+↑(15:Nat)=base k-36 by omega] at u
  rw [Socket.amended,Nat.testBit_xor,u]
  cases c
  · simp [change]
  rw [change,if_pos rfl,Copy.flip,show true.toNat=1 by rfl,Nat.mul_one,Nat.testBit_two_pow]
  split
  · rw [decide_eq_true (by unfold pinAt at *;omega),Bool.xor_true]
  rw [decide_eq_false (by unfold pinAt at *;omega),Bool.xor_false]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill.Socket
