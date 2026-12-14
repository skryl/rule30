import Rule30.PacketSections

/-!
A 13-digit relay. Five scans transfer the low bit to a new active
boundary even when the other bit of the input digit varies. The
12 following input digits of the preceding scan are a fixed word.
-/
namespace Rule30.Diagonal.Packets
open Sections
open GrowingWord (append write last one two three put)

def drive := [three,three,one,two,two,three,two,three,three,zero,two,two]

def relay (d : Digit) := d :: write d drive

theorem relay_size (d : Digit) : (relay d).length = 13 := by
  rw [relay,List.length_cons,GrowingWord.length_write]
  rfl

theorem drive_end (d : Digit) : last d drive = one := by
  rcases d with ⟨a,b⟩
  cases a <;> cases b <;> decide

def route (x : Bool) : List Key :=
  [finalKey x,.reflect,.complement,.reflect,.complement]

def key (i : Fin 3) : Key :=
  if i.val=2 then .complement else if i.val=1 then .add else .reflect

theorem onto (q : Key) : ∃ i, key i = q := by
  cases q
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

theorem checkRelay (a x b : Bool) (c d e f : Fin 3) :
    (through (relay (a,x)) [key f,key e,key d,key c,
      if b then .add else .reflect,.complement,.reflect]).2 =
      .complement :: .reflect :: route x := by
  decide +revert +kernel


end Rule30.Diagonal.Packets
