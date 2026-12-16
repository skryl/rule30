import Rule30.ForwardLoomBraidBell110BobbinFinite

namespace Rule30.ForwardLoom.Bobbin.Port
open Rule30.HiddenTile
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rule30.ForwardLoom.Braid.Bell110Dock
open Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.ForwardLoom.Braid.Bell110Dock.East.Link (Ladder.install)

open Packet (Has agree)
open Fifo (compiled)

def pair (b : Bool) : Word := if b then [false,false,true,false] else []
def packed (b : Bool) : Nat := if b then 0x30220421088210842 else 0x18110210842

theorem pairStatus (b : Bool) : drains (pair b) ↔ b=false := by
  cases b
  · exact ⟨fun _ => rfl,fun _ => ⟨0,rfl⟩⟩
  have good : Fifo.Depth.Open [2] := by
    refine ⟨List.cons_ne_nil _ _,?_⟩
    intro r h
    rw [List.mem_singleton] at h
    rw [h];decide
  refine iff_of_false ?_ (by decide)
  rw [drains,Fifo.halt]
  rintro ⟨k,h⟩
  exact Fifo.Depth.survives _ good k h

set_option maxHeartbeats 17000000 in
theorem verified : ∀b : Bool,∀i : Fin 67,
    (packed b).testBit i.val=encoded (pair b) i.val := by decide +kernel

theorem bits (b : Bool) (i : Nat) : (packed b).testBit i=encoded (pair b) i := by
  by_cases u : i<67
  · exact verified b ⟨i,u⟩
  have v : ↑(compiled (pair b)).length+(21:Int)≤↑i := by
    have h : (compiled (pair b)).length≤46 := by cases b <;> decide
    omega
  rw [encoded,blank _ _ v]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by cases b <;> decide : packed b<2^67)
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))

theorem reaches (b : Bool) :
    Has (East.board (encoded (pair b))) 0 (10061+8) (packed b) := by
  intro i _
  rw [East.board,if_neg (by omega),if_neg (by omega),Int.zero_add]
  exact bits b i

set_option maxHeartbeats 44000000 in
set_option maxRecDepth 48000 in
theorem checked : ∀b : Bool,agree 8 (Link.upper (packed b)) 182=true := by decide +kernel

theorem contact (b : Bool) :
    Has (face (East.board (encoded (pair b)))) 0 8 182 :=
  (Link.Ladder.upper (East.initial _) (reaches b)).replace (by decide) (checked b)

theorem atSite (b : Bool) :
    Has (run (East.board (encoded (pair b))) 10055) 8 6 45 := by
  intro j l
  have u := contact b (2+j) (by omega)
  rw [face,Braid.view,show (6:Int)+(0+↑(2+j:Nat))=8+↑j by omega] at u
  have z : ∀i : Fin 6,(45:Nat).testBit i.val=(182:Nat).testBit (2+i.val) := by decide
  exact (z ⟨j,l⟩).trans u

theorem firstProbe (b : Bool) : Fires (East.board (encoded (pair b))) 0 := by
  refine ⟨fun _ l => (Nat.not_lt_zero _ l).elim,?_⟩
  have g := atSite b
  rw [East.physical,Nat.mul_zero,Nat.zero_add]
  have q : run (East.board (encoded (pair b))) 10055 9=false := (g 1 (by decide)).symm
  rw [q]
  exact (g 2 (by decide)).symm

theorem perpetual (b : Bool) :
    First (alarm (East.board (encoded (pair b)))) 11400 :=
  ((East.initial _).first (firstProbe b)).2

theorem anyCutoff (n : Nat) (b : Bool) : First (alarm (origin n (pair b))) 11400 :=
  (Link.Ladder.first (firstProbe b) (Nat.zero_le _)).2

theorem wrong (n : Nat) : (∃t,alarm (origin n (pair true)) t) ∧ ¬reader (origin n (pair true)) :=
  ⟨⟨_,(anyCutoff n true).1⟩,fun h =>
    Bool.noConfusion ((pairStatus true).mp ((exactReader _ _).mp h))⟩

end Rule30.ForwardLoom.Bobbin.Port
