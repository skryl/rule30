import Rule30.CopperLoomWitness

/-! Four independent data masks in a fixed sixteen-cell interval. Both equality checks use ordinary Rule 30 ticks. -/
namespace Rule30.Copper.Desk
open Rotor.Front.Pair.Compass hiding bit base clock after
open Queue.Flare
open Queue.Flare.Drift.Meet (station)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (base trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit deadline)
open Packet (Has evolve)
open ForwardLoom.Bobbin.Fifo
open Center.Reverse (word)
set_option Elab.async false

variable {x : Row} {k : Nat} {a b c d : Bool}

def mask (a b c d : Bool) := 10571 ^^^ (32*a.toNat) ^^^ (768*b.toNat) ^^^
    (20480*c.toNat) ^^^ (34816*d.toNat)
def stamp (a b c d : Bool) := 0x841f4627477be47839b9948797ce216b ^^^
    ((mask a b c d) <<< 70)

def row (k : Nat) (a b c d : Bool) : Row := fun z =>
  let j := z-(base k+6)
  bare z ^^ (decide (0≤j) && (mask a b c d).testBit j.toNat)

def Pad (x : Row) (k : Nat) (a b c d : Bool) :=
  ∀z<base k+64,x z=row k a b c d z

theorem installed (k : Nat) (a b c d : Bool) : Pad (row k a b c d) k a b c d :=
  fun _ _ => rfl

theorem Pad.lower (h : Pad x k a b c d) : Base x (base k+6) 53 := by
  intro z l
  rw [h _ (by omega),row]
  rw [decide_eq_false (by omega),Bool.false_and,Bool.xor_false,bare]
  exact same (by unfold base;omega)

private theorem plate :
    ∀i : Fin 128,(0x841f4627477be47839b9948797ce216b : Nat).testBit i.val=
      bit (-17+↑i.val) := by decide +kernel

theorem Pad.packet (h : Pad x k a b c d) : Has x (base k-64) 128 (stamp a b c d) := by
  intro i l
  rw [stamp,Nat.testBit_xor,Nat.testBit_shiftLeft,h _ (by omega),row]
  rw [bare,same (j:=-17+↑i) (by unfold base;omega),←show _=bit (-17+↑i) from
    plate ⟨i,l⟩]
  by_cases g : i<70
  · simp only [decide_eq_false (by omega : ¬ 0≤base k-64+↑i-(base k+6)),
      decide_eq_false (by omega : ¬70≤i),Bool.false_and]
  rw [show base k-64+↑i-(base k+6)=↑(i-70:Nat) by omega]
  simp [show 70≤i by omega]

end Rule30.Copper.Desk
