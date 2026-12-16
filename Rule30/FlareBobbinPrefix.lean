import Rule30.FlareBobbinLoad

/-! The generic Flare board has a fixed 41-bit or 50-bit prefix after two Y or five X records, respectively. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Prefix

open ForwardLoom.Bobbin.Fifo (Digit Tape scan load letters)
open Pulse (Word)
open Center (word_bit)
open Center.Reverse (short crop)
set_option Elab.async false
variable {x : Row} {a : Int} {b : Bool} {i t j n : Nat}

def records (b : Bool) : Word :=
  if b then [true,true] else [false,false,false,false,false]

def key (b : Bool) := if b then 0x61fad99e78 else 0x1b620fad99e78
def width (b : Bool) (i : Nat) := if b then 41-(i-1)/4 else 50-i/2
def stop (b : Bool) := if b then 38 else 49

def boardAt (n : Nat) (b : Bool) (u : Word) := (code n).row (ForwardLoom.Bobbin.Fifo.load (records b++u))

def Preset (x : Row) (a : Int) (b : Bool) :=
  Base x a 47 ∧ Center.Reverse.word x a (width b 0)=key b

theorem Preset.socket (h : Preset x a b) : Socket x a := by
  refine ⟨h.1,?_⟩
  rw [←Port.shrink _ _ (width b 0) 30 (by cases b <;> decide),h.2]
  cases b <;> rfl

theorem packedY (u : Word) :
    fuel (scan 0 (ForwardLoom.Bobbin.Fifo.load (records true++u)))%2^41=key true := by
  rw [ForwardLoom.Bobbin.Fifo.input]
  let v := exchange (value ⟨1,letters (records true++u)⟩)
  have z : v%2^9=138 := by
    change exchange (1+8*(2+8*(2+8*digits (letters u))))%2^9=138
    unfold exchange
    omega
  have g : fuel ⟨1,letters (records true++u)⟩%2^41=
      (0xfad99e78+2^32*((0xeb ^^^ v)%2^9))%2^41 := by
    unfold fuel v
    omega
  rw [g,Nat.xor_mod_two_pow,z]
  decide +kernel

theorem packedX (u : Word) :
    fuel (scan 0 (ForwardLoom.Bobbin.Fifo.load (records false++u)))%2^50=key false := by
  rw [ForwardLoom.Bobbin.Fifo.input]
  let v := exchange (value ⟨1,letters (records false++u)⟩)
  have z : v%2^18=112331 := by
    change exchange (1+8*(3+8*(3+8*(3+8*(3+8*(3+8*digits (letters u)))))))%2^18=112331
    unfold exchange
    omega
  have g : fuel ⟨1,letters (records false++u)⟩%2^50=
      (0xfad99e78+2^32*((0xeb ^^^ v)%2^18))%2^50 := by
    unfold fuel v
    omega
  rw [g,Nat.xor_mod_two_pow,z]
  decide +kernel

theorem ready (n : Nat) (b : Bool) (u : Word) : Preset (boardAt n b u) (site n) b := by
  rw [boardAt,placed]
  refine ⟨Rounds.base _ _,(Rounds.packed (top n _) _).trans ?_⟩
  cases b
  · exact packedX u
  exact packedY u

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Prefix
