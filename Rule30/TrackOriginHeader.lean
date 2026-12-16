import Rule30.TrackOriginRoot

namespace Rule30.TrackOrigin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Spur
open DoubleRelay.Bobbin.Track hiding frame
open DoubleRelay.Bobbin
open Ruler (frame)
set_option Elab.async false

variable {p : CTS.Program} {u v w P : Word} {k i j s t n : Nat} {d : Int}

open Rotor.Front.Pair.Compass
open HeadSplit (header)

/-- A single low bit, the raw input, then the fixed program header.
Both sentinels are provided by HeadSplit.header. -/
def tag (p : CTS.Program) (w : Word) : Word := false::(w++data p)
def board (p : CTS.Program) (w : Word) : Panel := Chime.device (tag p w)
def root (p : CTS.Program) (w : Word) := (board p w).e.seed

theorem raw (p : CTS.Program) (w : Word) :
    root p w=header (tag p w).length (Watched.pack (tag p w)) := rfl

theorem tail (p : CTS.Program) (w : Word) :
    ∀ i>(↑(tag p w).length:Int)+1,root p w i=false := HeadSplit.above _ _

theorem endBit (p : CTS.Program) (w : Word) :
    root p w (↑(tag p w).length+1)=true := by
  rw [raw,header,if_pos (.inr rfl)]

theorem tagBit (p : CTS.Program) (w : Word) (i : Nat) (e : i<(tag p w).length) :
    root p w (↑i+1)=(tag p w)[i] := by
  rw [raw,header,if_neg (by omega),if_pos (by omega),Int.add_sub_cancel,show (↑i:Int).toNat=i by omega,
    Watched.pack_bit,List.getElem?_eq_getElem e]
  rfl

theorem ready (p : CTS.Program) (w : Word) : Root (root p w) :=
  ⟨(board p w).e.start,tagBit p w 0 (by simp [tag]),_,tail p w⟩

theorem shorter (h : root p u=root p v) : (tag p u).length≤(tag p v).length := by
  apply Nat.le_of_not_lt
  intro q
  have z := endBit p u
  rw [h,tail p v _ (by omega)] at z
  contradiction

theorem recover (h : root p u=root p v) : u=v := by
  have t : tag p u = tag p v := by
    refine List.ext_getElem (Nat.le_antisymm (shorter h) (shorter h.symm)) ?_
    intro i a b
    rw [←tagBit _ _ i a,←tagBit _ _ i b,h]
  simpa only [tag,List.cons.injEq,true_and,List.append_cancel_right_eq] using t

theorem unique (m : Match (frame (root p u) s) (frame (root p v) t) d) :
    u=v ∧ s=t ∧ d=0 := by
  obtain ⟨e,f,h⟩ := frames (ready _ _) (ready _ _) m
  exact ⟨recover h,e,f⟩

theorem stored (p : CTS.Program) (w : Word) (k : Nat) :
    Tally.stored (tag p w).length 1 ((board p w).stream k)=tag p w := retained _ _


end Rule30.TrackOrigin
