import Rule30.CompassQueueFlareBeaconBoard

/-! The rising edge is a literal eight-cell word at one fixed
position. On the negative input the wall enters a closed set at
the comparison time. No later observation is required. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
open Center.Reverse (word crop short)
open Ruler (frame)
open Rounds (packed Protected persist)

def alarm : Detector := ⟨6,[true,false,true,false,false,false,false,true],by decide⟩

theorem fires (x : Row) : alarm.fires x ↔ word x 6 8=133 := by
  have w : ∀ i : Fin 8,alarm.pattern.get i=(133:Nat).testBit i.val := by decide +kernel
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases g : i<8
    · rw [Center.word_bit x _ g]
      exact (h ⟨i,g⟩).trans (w ⟨i,g⟩)
    have p := Nat.pow_le_pow_right (by decide : 0<2) (show 8≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short x 6 8) p),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 133<2^8 by decide) p)]
  intro h i
  rw [w i,←h,Center.word_bit x _ (show i.val<8 from i.isLt)]
  rfl

variable (k : Nat) (b : Bool)

theorem before (s : Nat) (l : s<ticks k) : ¬alarm.fires (run (board k b) s) := by
  intro a
  by_cases e : s<ticks k-17
  · have h : run (board k b) s 13=true := a ⟨7,by decide⟩
    have z := Pulse.dark (j:=pos k+24) (fun i h => blank k b i (by omega)) s
    have f := z.2 (13-↑s) (by unfold pos;omega)
    rw [frame,Int.sub_add_cancel,h] at f
    contradiction
  rw [fires,packed (atTime k b s (by omega))] at a
  let i := s-(ticks k-17)
  have d : s=ticks k-17+i := by unfold i;omega
  rw [d,add,window,show ticks k-(ticks k-17+i)=17-i by unfold i ticks at *;omega] at a
  exact earlier b ⟨i,by omega⟩ a

theorem contact : alarm.fires (run (board k b) (ticks k)) ↔ b=true := by
  rw [fires,packed (here k b)]
  cases b <;> decide

theorem data : run (board k b) (ticks k) 6=b := by
  have h := here k b 0
  cases b <;> exact h

theorem sameGuard (i : Fin 7) :
    run (board k b) (ticks k) (7+↑i.val)=run (board k false) (ticks k) (7+↑i.val) := by
  rw [show (7:Int)+↑i.val=6+↑(i.val+1:Nat) by omega,here,here]
  revert i
  cases b <;> decide +kernel

theorem toggled :
    alarm.fires (Copy.flip (run (board k b) (ticks k)) 6) ↔ b=false := by
  have h : Fast.Top (Copy.flip (run (board k b) (ticks k)) 6) 6 (final b ^^^ 2^0) := by
    intro i
    rw [Copy.flip,here,Nat.testBit_xor,Nat.testBit_two_pow]
    split
    · rw [decide_eq_true (by omega),Bool.xor_true]
    rw [decide_eq_false (by omega),Bool.xor_false]
  rw [fires,packed h]
  cases b <;> decide

theorem lock : Protected endpoint 0 0 := by
  constructor
  · exact baseEnd
  change (shield 0).testBit (word endpoint 6 9)=true
  rw [packed topEnd]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem avoid : ∀ j : Fin 11,∀ y : Fin 512,
    (shield j.val).testBit y.val=true → y.val%256≠133 := by decide +kernel

theorem sealed {x : Row} {t : Nat} (h : Protected x 0 t) : ¬alarm.fires x := by
  rw [fires,←crop x 6 8]
  exact avoid ⟨t%11,by omega⟩ ⟨word x 6 9,short ..⟩ h.2

theorem silent (s : Nat) : ¬alarm.fires (run (board k false) s) := by
  by_cases l : s<ticks k
  · exact before k false s l
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show ticks k≤s by omega)
  change ¬alarm.fires (run (base k) _)
  rw [run_add,endRun]
  exact sealed (persist lock u)

theorem verdict : alarm.eventually (board k b) ↔ b=true := by
  refine ⟨?_,fun h => ⟨_,(contact k b).mpr h⟩⟩
  rintro ⟨s,h⟩
  cases b
  · exact False.elim (silent k s h)
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
