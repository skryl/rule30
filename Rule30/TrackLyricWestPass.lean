import Rule30.TrackLyricWestLine

/-! The first high of every nonempty Weave tape comes in one of
the first two commands and appends twelve bits. From this point on,
every launch in the enabled band has rank at least the initial width.
The intervening commands need no assumption on growth or halting. -/
namespace Rule30.TrackLyric.West
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option maxRecDepth 1100

theorem room {k q : Nat} {v w : Word} (a : armed q)
    (e : q+(Queue.body w+1)=scale k v)
    (l : w.length+12≤k+v.length) : w.length≤rank q := by
  apply Nat.le_of_not_gt
  intro g
  have h := Nat.pow_le_pow_right (by decide : 0<8) (Nat.le_of_lt g)
  have r := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<8) l) (range k v)
  rw [Nat.pow_add,show (8:Nat)^12=68719476736 by decide] at r
  have := size w
  unfold armed target at a
  omega

theorem lengthNext (p : CTS.Program) (w : Word) (k : Nat) :
    k+(line p w k).length≤k+1+(line p w (k+1)).length := by
  change k+(HiddenTile.Ivy.Fifo.line p w k).length≤
    k+1+(HiddenTile.Ivy.Fifo.line p w (k+1)).length
  rw [HiddenTile.Ivy.Fifo.tick]
  cases HiddenTile.Ivy.Fifo.line p w k with
  | nil => simp [HiddenTile.Ivy.Fifo.takeOne]
  | cons b v =>
    cases b <;> simp [HiddenTile.Ivy.Fifo.takeOne] <;> omega

variable (P : Word)

theorem afterFirst (w : Word) :
    (Weave.input (false::w)).length+12≤
      1+(line (Track.Latch.table P) (Weave.input (false::w)) 1).length := by
  let u := [false,false,false,false,false,false,false]++Weave.input w
  let z := [false,false,true,false,false,false,false,false,false,false,false,false]
  change (true::u).length+12≤1+(u++z).length
  simp only [List.length_cons,List.length_append,show z.length=12 by rfl]
  omega

theorem afterTwo (w : Word) :
    (Weave.input (true::w)).length+12≤
      2+(line (Track.Latch.table P) (Weave.input (true::w)) 2).length := by
  let u := [false,false,false,false,false,false]++Weave.input w
  let z := [false,false,false,true,false,false,false,false,false,false,false,false]
  change (false::true::u).length+12≤2+(u++z).length
  simp only [List.length_cons,List.length_cons,List.length_append,show z.length=12 by rfl]
  omega

variable {P w : Word} {k t : Nat}

theorem warm (v : w≠[]) (o : opening (Track.Latch.table P) (Weave.input w) k t) :
    t/period (Track.Latch.table P)≤3 ∨ (Weave.input w).length+12≤
      k+(line (Track.Latch.table P) (Weave.input w) k).length := by
  have h := (measured o).2
  cases k with
  | zero =>
    left
    change _+(Queue.body (Weave.input w)+1)=
      8^0*(Queue.body (Weave.input w)+1) at h
    rw [Nat.pow_zero,Nat.one_mul] at h
    omega
  | succ k =>
    obtain ⟨b,y,rfl⟩ := List.exists_cons_of_ne_nil v
    cases b with
    | false =>
      right
      clear h o
      induction k with
      | zero => exact afterFirst P y
      | succ k ih => exact Nat.le_trans ih (lengthNext ..)
    | true =>
      cases k with
      | zero =>
        left
        let u := [true,false,false,false,false,false,false]++Weave.input y
        change _+(Queue.body (false::u)+1)=8^1*(Queue.body u+1) at h
        rw [Queue.body] at h
        omega
      | succ k =>
        right
        clear h o
        induction k with
        | zero => exact afterTwo P y
        | succ k ih => exact Nat.le_trans ih (lengthNext ..)

theorem ample (v : w≠[]) (o : opening (Track.Latch.table P) (Weave.input w) k t)
    (a : armed (t/period (Track.Latch.table P))) :
    (Weave.input w).length≤rank (t/period (Track.Latch.table P)) := by
  rcases warm v o with u|u
  · have l : 0<8^(rank (t/period (Track.Latch.table P))) := Nat.pow_pos (by decide)
    unfold armed at a
    omega
  exact room a (measured o).2 u

end Rule30.TrackLyric.West
