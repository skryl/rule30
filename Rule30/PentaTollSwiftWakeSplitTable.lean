import Rule30.PentaTollSwiftWakeSplitPrefix

/-!
Finite verification of the settling phase for the west edge of
every gate array. The two neighboring packet parameters range over
all eight input triples and an absent packet. The check also allows
a hole before the final packet.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split
open Clock Carrier
set_option Elab.async false
set_option maxHeartbeats 2400000

def choice (n : Fin 9) : Option Inputs :=
  if n.val=8 then none else
    some ⟨n.val.testBit 0,n.val.testBit 1,n.val.testBit 2⟩

def bitC (p : Option Inputs) := present p Inputs.c
def lower (a b c : Bool) := (a ^^ b) && !(c && a)
def finalWord (a b c : Bool) : Nat :=
  if a && b then 204764027 else if lower a b c then 586278675 else 49407763

theorem covers (p : Option Inputs) : ∃ n,choice n=p := by
  cases p with
  | none => exact ⟨⟨8,by decide⟩,rfl⟩
  | some p =>
    cases p with
    | mk a b c =>
      refine ⟨⟨a.toNat+2*b.toNat+4*c.toNat,by cases a <;> cases b <;> cases c <;> decide⟩,?_⟩
      cases a <;> cases b <;> cases c <;> decide +kernel

private theorem finite :
    ∀ a b : Bool,∀ n m : Fin 9,
      iterate (code a b (choice n) (choice m)) 36 % 2^30=
        finalWord a b (bitC (choice n)) := by decide +kernel

theorem calculated (a b : Bool) (p q : Option Inputs) :
    iterate (code a b p q) 36 % 2^30=finalWord a b (bitC p) := by
  obtain ⟨n,rfl⟩ := covers p
  obtain ⟨m,rfl⟩ := covers q
  exact finite _ _ n m

theorem settled (w : List Inputs) (a b : Bool) :
    Prefix (ray (row w a b) 36) (finalWord a b (bitC (near w 1))) := by
  have e := truncate (follows (rooted w a b) (prepared w a b) 36)
  rw [calculated] at e
  exact e

theorem period (a b c : Bool) :
    iterate (finalWord a b c) 8 % 2^30=finalWord a b c := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem recurring (w : List Inputs) (a b : Bool) :
    Returns (row w a b) 29 36 8 := by
  have h := settled w a b
  have g := truncate (follows ((rooted w a b).after 36) h 8)
  rw [period,←Carrier.add] at g
  exact matchPrefix ((rooted w a b).after _) ((rooted w a b).after _) g h

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split
