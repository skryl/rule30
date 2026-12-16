import Rule30.PentaNeedleTaps

/-! The first two commands regenerate the input pair. The next two
consume that first generation and issue one second-generation symbol.
The last command differentiates exhaustion from a permanent cycle. -/
namespace Rule30.Penta.Needle.One
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def input (b : Bool) : Word := [!b,b]
def program : CTS.Program where
  size := 5
  positive := by decide
  rules i := match i.val with
    | 0 => [true,false]
    | 1 => [false,true]
    | 2 => [false]
    | 3 => [true]
    | _ => [false,false,false,false,true]

def initial (b : Bool) := CTS.initial program (input b)
def tape (b : Bool) := line program (input b)

theorem loop (n : Nat) :
    iterateSource CTS.next (initial true) (n+9)=iterateSource CTS.next (initial true) (n+4) :=
  rfl

theorem live : ∀n, ¬CTS.halted (iterateSource CTS.next (initial true) n)
  | 0 => by intro h;cases h
  | 1 => by intro h;cases h
  | 2 => by intro h;cases h
  | 3 => by intro h;cases h
  | 4 => by intro h;cases h
  | 5 => by intro h;cases h
  | 6 => by intro h;cases h
  | 7 => by intro h;cases h
  | 8 => by intro h;cases h
  | n+9 => by rw [loop];exact live (n+4)

theorem halts (b : Bool) : Halts CTS.next CTS.halted (initial b) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨5,rfl⟩ rfl
  exact iff_of_false (fun ⟨n,h⟩ => live n h) (by decide)

theorem generations (b : Bool) : tape b 2=input b ∧ tape b 4=[b] ∧
    tape b 2=HiddenTile.Ivy.Fifo.table program b.toNat ∧
    tape b 4=HiddenTile.Ivy.Fifo.table program (2+b.toNat) := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem active (b : Bool) (i : Fin 5) : tape b i.val ≠ [] ∧ i.val+(tape b i.val).length≤5 := by
  exact (show ∀ b : Bool,∀i : Fin 5,
    tape b i.val≠[] ∧ i.val+(tape b i.val).length≤5 by decide +kernel) b i

def calendar (b : Bool) : Nat → Stamp
  | 0 => ⟨2,0⟩
  | 1 => if b then ⟨2,8⟩ else ⟨4,32⟩
  | 2 => ⟨4,if b then 68 else 64⟩
  | 3 => if b then ⟨4,96⟩ else ⟨5,208⟩
  | _ => ⟨5,272⟩

theorem listed (b : Bool) (i : Fin 5) :
    book (bit b) i.val (tape b i.val)=calendar b i.val :=
  (show ∀c : Bool,∀j : Fin 5,
    book (bit c) j.val (tape c j.val)=calendar c j.val by decide +kernel) b i

end Rule30.Penta.Needle.One
