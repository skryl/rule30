import Rule30.ForwardLoomBraidBell110BobbinHeader

namespace Rule30.ForwardLoom.Bobbin.Port
open Rule30.HiddenTile
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rule30.ForwardLoom.Braid.Bell110Dock
open Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.ForwardLoom.Braid.Bell110Dock.East.Link (Ladder.install)

open Fifo (scan turns)

/-- Valid ordinary Bobbin inputs, without the compiler. -/
def mimic (m : Nat) := program ++ List.replicate (1+5*m) false

theorem pads (m : Nat) : scan 1 (List.replicate (1+5*m) false)=⟨2,[]⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 1+5*(m+1)=(1+5*m)+5 by omega]
    exact ih

theorem digits (m : Nat) : scan 0 (mimic m)=⟨2,[0,2,1,3,4]⟩ := by
  rw [mimic,Fifo.scan.append,show scan 0 program=⟨1,[0,2,1,3,4]⟩ from rfl]
  exact congrArg (Fifo.pre [0,2,1,3,4]) (pads m)

theorem generations (m : Nat) :
    turns (scan 0 (mimic m)) 2=⟨4,[4,1,2,4,1]⟩ := by rw [digits];rfl

theorem survives (m : Nat) : ¬drains (mimic m) := by
  unfold drains
  rw [Fifo.halt]
  rintro ⟨n,h⟩
  by_cases b : n<2
  · rw [digits] at h
    rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
    · exact List.cons_ne_nil _ _ h
    exact List.cons_ne_nil _ _ h
  rw [show n=2+(n-2) by omega,Fifo.turns.add,generations] at h
  have good : Fifo.Depth.Open [4,1,2,4,1] := by
    refine ⟨List.cons_ne_nil _ _,?_⟩
    intro r u
    simp only [List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl|rfl|rfl|rfl <;> decide
  exact Fifo.Depth.survives _ good _ h

theorem alike (west : Row) (m : Nat) (i : Int) (l : i<22+5*↑m) :
    row west (mimic m) i=row west [] i := by
  rw [row,row]
  split
  · rfl
  rename_i a
  let j := i.toNat
  have z : (j:Int)=i := by unfold j;omega
  have size : j<(mimic m).length := by
    rw [mimic,List.length_append,List.length_replicate,fixedLength];omega
  rw [←z,read,read,List.nil_append,List.getElem?_append_left size]
  by_cases h : j<program.length
  · rw [mimic,List.getElem?_append_left h]
  rw [mimic,List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega : program.length≤j)]
  simp [List.getElem?_replicate]
  split <;> rfl

end Rule30.ForwardLoom.Bobbin.Port
