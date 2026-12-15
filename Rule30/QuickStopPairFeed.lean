import Rule30.QuickStopTandemResult

/-! Two independently set input bits drive four unedited Rule 30
orbits. A common stationary decoder takes one cyclic tag step every
22 ticks. The source table is (ε, 01) and the input is 0a0b0. -/
namespace Rule30.Quick.Stop.Free.Port.PairFeed

open Tandem (Pins Word bits wires code writes count due)

def size (p : Pins) : Nat :=
  if !p 26 && (p 27 ^^ p 39) then 1
  else if !p 21 || (p 31 == p 33) then
    if p 37 && !p 42 then 3 else if p 29 then 4 else 2
  else if p 32 then 5 else 0

def front (p : Pins) := p 38 ^^ (!p 35 && p 41 && !p 51)
def enable (p : Pins) := p 21 == p 35
def slots (p : Pins) : Word :=
  [front p,
   !p 25 && (p 26 ^^ (!p 50 || (p 32 ^^ (p 30 || p 36)))),
   p 22 ^^ p 43 ^^ (p 47 || (p 34 ^^ p 51)),
   p 25 ^^ (p 30 || (p 46 && p 48)),
   p 34]
def read (p : Pins) := (slots p).take (size p)
def tape (x : Row) := read (wires x)
def head (x : Row) := front (wires x)
def gate (x : Row) := enable (wires x)
def append (x : Row) := head x && gate x

def seed (a b : Bool) : Nat :=
  0x949be54cc61a5a8e ^^^ (if a then 0 else 2^35) ^^^ (if b then 0 else 2^47)
def initial (a b : Bool) := seedRow (seed a b)
def command (a b : Bool) (j : Nat) := run (initial a b) (22*j)
def packed (a b : Bool) (j : Nat) := raw (seed a b) (2*j)

def input (a b : Bool) : Word := [false,a,false,b,false]
def queue (a b : Bool) : Nat → Word
  | 0 => input a b
  | j+1 => (queue a b j).tail ++ if writes a b j then Tandem.code else []

theorem inputs (a b : Bool) :
    initial a b 36=a ∧ initial a b 48=b ∧
    initial false b=Triplet.flip (initial true b) 36 ∧
    initial a false=Triplet.flip (initial a true) 48 := by
  change wires (initial a b) 36=a ∧ wires (initial a b) 48=b ∧ _
  unfold initial
  rw [Tandem.wires_seed,show (36:Int)=1+↑(35:Nat) by decide,Triplet.one,
    show (48:Int)=1+↑(47:Nat) by decide,Triplet.one]
  cases a <;> cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem source : ∀ a b : Bool,∀ j : Fin 10,j.val≤count a b →
    (queue a b j.val=
      (iterateSource CTS.next (CTS.initial Triplet.program (input a b)) j.val).tape ∧
    (queue a b j.val=[] ↔ j.val=count a b) ∧
    (j.val<count a b →
      writes a b j.val=(decide (j.val%2=1) && (queue a b j.val).headD false))) := by
  decide +kernel

private theorem tests : ∀ a b : Bool,∀ k : Fin 18,k.val<2*count a b →
    Triplet.check (raw (seed a b) k)=true := by decide +kernel

theorem snapshot (a b : Bool) {j : Nat} (l : j≤count a b) :
    command a b j=seedRow (packed a b j) := by
  have m := Tandem.bound a b
  rw [command,initial,show 22*j=11*(2*j) by omega]
  exact Tandem.replay (fun k t => tests a b ⟨k,by omega⟩ (by dsimp;omega))

end Rule30.Quick.Stop.Free.Port.PairFeed
