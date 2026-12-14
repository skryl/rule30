import Rule30.PacketSupplyLoad

/-!
One 20-digit record. The first seven digits pass the control
to a target. The remaining thirteen carry the result to the next input.
All table checks allow arbitrary continuations of an active prefix.
-/
namespace Rule30.Diagonal.Packets.Mini
open Sections
open GrowingWord (one two three write last append put)

def op (b x : Bool) : List Digit :=
  (true,x) :: if b then [two,zero,two,three,three,two]
    else [zero,one,two,one,zero,two]

theorem op_size (b x : Bool) : (op b x).length = 7 := by cases b <;> rfl

def warm (b : Bool) : List Key :=
  if b then [.reflect,.complement] else [.complement,.add]

def driver := [three,three,one,zero,zero,zero,two,zero,zero,two,two,one]

def pulse (d : Digit) := d :: write d driver

theorem pulse_size (d : Digit) : (pulse d).length = 13 := by
  rw [pulse,List.length_cons,GrowingWord.length_write];rfl

theorem driver_end (d : Digit) : last d driver = two := by
  rcases d with ⟨a,b⟩;cases a <;> cases b <;> decide

def sendKeys (x : Bool) : List Key :=
  [finalKey x,.reflect,.reflect,.complement,.add]

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

theorem op_check (b x a : Bool) (c d : Fin 3) :
    (through (op b x) [key d,key c,if a then .add else .reflect,.complement,.reflect]).2 =
      .complement :: .reflect :: finalKey (!(x && b)) :: warm b := by
  decide +revert +kernel

theorem pulse_check (a x b : Bool) (c d e f : Fin 3) :
    (through (pulse (a,x)) [key f,key e,key d,key c,
      if b then .add else .reflect,.complement,.reflect]).2 =
      .complement :: .reflect :: sendKeys x := by
  decide +revert +kernel

end Rule30.Diagonal.Packets.Mini
