import Rule30.ForwardLoomBraidBell110LatchProbe

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)
set_option maxHeartbeats 60000000
set_option maxRecDepth 48000

def seedBits (a : Bool) := 0x6ba1c7a9a842040e ^^^ (a.toNat<<<54)
def seed (a : Bool) := board (literal (seedBits a))
def firstWord (a : Bool) := if a then 38 else 42
def nextWord (a : Bool) := if a then 12 else 45

theorem oneCell (i : Int) : seed true i ≠ seed false i ↔ i=54 := by
  by_cases h : i<0
  · simp only [seed,board,if_pos h]
    split <;> simp <;> omega
  rw [seed,seed,board,board,if_neg (by omega),if_neg h,if_neg (by omega),if_neg h,literal,literal]
  by_cases l : i<63
  · have a : ∀k : Fin 63,
        (seedBits true).testBit k.val ≠ (seedBits false).testBit k.val ↔ k.val=54 := by decide +kernel
    exact (a ⟨i.toNat,by omega⟩).trans (by dsimp;omega)
  have z (b : Bool) : (seedBits b).testBit i.toNat=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (by cases b <;> decide : seedBits b<2^63) (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [z,z]
  simp;omega

theorem firstCheck : ∀a : Bool,agree 6 (aperture (seedBits a) 0>>>2) (firstWord a)=true :=
  by decide +kernel

theorem nextCheck : ∀a : Bool,agree 6 (aperture (seedBits a) 1>>>2) (nextWord a)=true :=
  by decide +kernel

theorem firstPacket (a : Bool) :
    Has (run (seed a) 10055) 8 6 (firstWord a) ∧ probe (seed a) 0=.listen := by
  have z := sampleExact (v:=seedBits a) (k:=0) (u:=firstWord a) (by cases a <;> decide)
    (by intro _;omega) (firstCheck a)
  rw [show code (firstWord a)=.listen by cases a <;> decide] at z
  exact z

theorem waiting (a : Bool) : Silent (seed a) 1 := by
  intro j l
  rw [show j=0 by omega]
  exact (firstPacket _).2

theorem nextPacket (a : Bool) :
    Has (run (seed a) 20135) 8 6 (nextWord a) ∧
    probe (seed a) 1=(if a then .ring else .sleep) := by
  have z := sampleExact (v:=seedBits a) (k:=1) (u:=nextWord a) (by cases a <;> decide)
    (waiting a) (nextCheck a)
  rw [show code (nextWord a)=(if a then .ring else .sleep) by cases a <;> decide] at z
  exact z

theorem positive : Fires (seed true) 1 := ⟨waiting true,(nextPacket true).2⟩
theorem negative : Disarms (seed false) 1 := ⟨waiting false,(nextPacket false).2⟩

theorem fired : First (mark (seed true)) 21481 ∧ First (alarm (seed true)) 21481 :=
  (initial _).first positive

theorem quiet (t : Nat) : ¬mark (seed false) t ∧ ¬alarm (seed false) t :=
  (initial _).noSignal negative t

theorem resultIff (a : Bool) :
    ((∃t,alarm (seed a) t) ↔ a=true) ∧ ((∃t,mark (seed a) t) ↔ a=true) := by
  cases a
  · exact ⟨iff_of_false (fun ⟨t,g⟩ => (quiet t).2 g) (by decide),
      iff_of_false (fun ⟨t,g⟩ => (quiet t).1 g) (by decide)⟩
  exact ⟨iff_of_true ⟨_,fired.2.1⟩ rfl,iff_of_true ⟨_,fired.1.1⟩ rfl⟩

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
