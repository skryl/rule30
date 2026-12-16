import Rule30.TrackChimeVaneLength

namespace Rule30.TrackChime.Vane
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready code span)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxHeartbeats 2500000
open Rule30.Plan.Packed (join)

/-! Characterize the eight-rule machine independently of any receiver. -/
open Rule30.DoubleRelay.Bobbin.Track
open Rule30.DoubleRelay.Bobbin.Track.Latch (Emitter)
open Rule30.DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Weave (Machine)

theorem base (n : Nat) : 2≤((Latch.machine P).state (false,core 0) n).2.length := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide +kernel
    | 1 => decide +kernel
    | 2 => decide +kernel
    | 3 => decide +kernel
    | 4 => decide +kernel
    | n+5 =>
      have a : (Latch.machine P).state (false,core 0) 5=
          (Latch.machine P).state (false,core 0) 3 := rfl
      rw [Nat.add_comm,Machine.advance,a,←Machine.advance]
      exact ih _ (by omega)

theorem prior (a b c : Bool) (h i : Nat) (l : i<2) :
    2≤((Latch.machine P).state (false,stem (length (h+1)) a b c) i).2.length := by
  have q := large h
  apply Latch.prior _ _ 0 _ _ _ l
  · rw [size (by rw [length];omega),length]
    change _%4=1
    omega
  rw [size (by rw [length];omega),length]
  change 8≤_
  omega

theorem stable (h n : Nat) : 2≤((Latch.machine P).state (false,core h) n).2.length := by
  induction h generalizing n with
  | zero => exact base _
  | succ h ih =>
    by_cases l : n<2
    · exact prior _ _ _ _ _ l
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
    rw [Machine.advance,core,contract,if_pos rfl]
    exact ih _

theorem halt (h : Nat) (b : Bool) :
    (∃i,((Latch.machine P).state (false,input h b) i).2.length=1) ↔ b=false := by
  constructor
  · rintro ⟨i,e⟩
    cases b
    · rfl
    by_cases l : i<2
    · have a := prior true true false h _ l
      unfold input at e
      omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
    rw [Machine.advance,input,contract,if_pos rfl] at e
    have := stable h j
    omega
  rintro rfl
  have := large h
  obtain ⟨j,v⟩ := Latch.converge P false (length h-5) (by omega)
  refine ⟨2+j,?_⟩
  rw [Machine.advance,input,contract,if_neg (by decide),v]
  rfl

theorem emitted (h : Nat) (b : Bool) : Emitter P (input h b) (b=false) :=
  Latch.Edge.of_unit (by unfold input stem; simp) (halt h b)

theorem delay {h i : Nat} {b : Bool} (e : ((Latch.machine P).state (false,input h b) i).2.length=1) :
    length (h+1)≤2^i := by
  have a := Latch.wide P (false,input h b) i
  rw [e,Nat.mul_one] at a
  change (input h b).length≤2^i at a
  rwa [input,size (by have := large (h+1);omega)] at a

end Rule30.TrackChime.Vane
