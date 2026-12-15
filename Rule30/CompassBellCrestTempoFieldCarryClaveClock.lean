import Rule30.CompassBellCrestTempoFieldCarryClaveSource

/-! A fixed period-fourteen stationary clock with a single raw comparison at site two. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


def seed : Nat := 0x1d0ce6bf
def base (i : Int) := if i<0 then Mast.west 4 (-1-i).toNat else seed.testBit i.toNat
def phase (t : Nat) := (4+t)%14
def tick (j : Nat) := 14*j+10
def answer (j : Nat) := tick j+2

def loss (r : Nat → Row) (t : Nat) := 14≤t ∧ r t 2≠r (t-14) 2
def onset (r : Nat → Row) (t : Nat) := loss r t ∧ ∀i,i<t → ¬loss r i
def rings (x : Row) := ∃t,loss (run x) t

theorem ready : Mast.State true base 4 := by
  have b : Acorn.Reads base 32 seed := by
    intro i _
    rw [base,if_neg (by omega),show (↑i:Int).toNat=i by omega]
  constructor
  · intro i
    rw [base,if_pos (by omega),show (-1-(-1-↑i):Int).toNat=i by omega]
  rw [show Mast.width true=32 by rfl,b.value]
  decide +kernel

theorem holds (t : Nat) : Mast.State true (run base t) (phase t) := by
  induction t with
  | zero => exact ready
  | succ t ih =>
    rw [run,show phase (t+1)=(phase t+1)%14 by unfold phase;omega]
    exact ih.next (by unfold phase;omega)

theorem raw (t i : Nat) (g : i<8) : run base t i=(Mast.fixed true (phase t)).testBit i :=
  Alto.fixed (holds t) _ g

theorem pulse (j d i : Nat) (l : i<8) :
    run base (14*j+d) i=(Mast.fixed true ((4+d)%14)).testBit i := by
  rw [raw _ _ l,show phase (14*j+d)=(4+d)%14 by unfold phase;omega]

theorem steady (t : Nat) (l : 14≤t) : run base t 2=run base (t-14) 2 := by
  have g (i : Nat) : run base i 2=Alto.beat true (phase i) := raw i 2 (by decide)
  rw [g,g,show phase (t-14)=phase t by unfold phase;omega]

def Driven (r : Nat → Row) (w : Word) :=
  ∀j,Earlier w j →
    (∀t (i : Nat),i<26 → t<tick j+i → r t i=run base t i) ∧
    (∀i : Nat,i≤25 → r (tick j+i) i=(run base (tick j+i) i ^^ symbol w j))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
