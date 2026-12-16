import Rule30.CompassQueueFlareDriftPanel

/-! The same physical column supplies the wait at every command and the halt alarm. All tape values through exhaustion, and forever on the live orbit, are read from the moving sites on actual Rule 30 rows. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

variable {n j t : Nat} {a b : Bool}

def active (a b : Bool) (j : Nat) := Duet.before (Duet.start a b) j

theorem alternate (j : Nat) :
    source false true j=if j%2=0 then Duet.start false true else Duet.singleton true := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have m : source false true (j+1)=CTS.next (source false true j) := Duet.advance ..
    rw [m,ih]
    by_cases l : j%2=0
    · rw [if_pos l,if_neg (by omega)];rfl
    rw [if_neg l,if_pos (by omega)];rfl

theorem running (j : Nat) : active false true j :=
  fun i _ => Duet.never 0 i

theorem gate (j : Nat) : clock (stamp j)=decide (j%2=1) := by
  rw [show stamp j=11*(26*(j/2))+j%2 by unfold stamp;omega,Mill.Socket.cycle]
  rcases (show j%2=0 ∨ j%2=1 by omega) with l|l <;> rw [l] <;> decide

theorem stamp_bounds (h : active a b j) (q : a=true ∨ b=false) :
    j≤Duet.commands a b ∧ stamp j≤858 := by
  have u : j≤Duet.commands a b := Nat.le_of_not_gt (fun g => h _ g (Duet.stopped q).2.1)
  exact ⟨u,(panel a b ⟨j,by omega⟩).1⟩

theorem sync (n : Nat) (h : active a b j) :
    run (board n a b) (stamp j) 2=decide (j%2=1) := by
  rw [←gate j]
  by_cases q : a=true ∨ b=false
  · exact ((outcome n a b).1 ((Duet.halts a b).mpr q)).1 _
      (by have := (stamp_bounds h q).2;unfold stop;omega)
  exact (outcome n a b).2 (fun v => q ((Duet.halts a b).mp v)) _

theorem baseKey (n j : Nat) :
    key (run bare (stamp j)) (rail n+↑(stamp j))=(if j%2=0 then 15 else 0) := by
  have h (i : Int) :
      run bare (stamp j) (rail n+↑(stamp j)+i)=bit (63+40*↑(j%2:Nat)+i) := by
    rw [Mill.Socket.orbit]
    exact same (by unfold rail lap stamp;omega)
  rw [key,Int.sub_eq_add_neg,Int.sub_eq_add_neg,h,h,
    show run bare (stamp j) (rail n+↑(stamp j))=bit (63+40*↑(j%2:Nat)+0) by simpa using h 0,h]
  rcases (show j%2=0 ∨ j%2=1 by omega) with l|l <;> rw [l] <;> decide

theorem reads (n : Nat) (h : active a b j) :
    sample n a b j=source a b j := by
  rw [sample,view,sync n h]
  by_cases q : a=true ∨ b=false
  · have c := stamp_bounds h q
    rw [observe _ _ _ c.2]
    exact Duet.eq_cfg (panel a b ⟨j,by omega⟩).2.1
  have r : a=false ∧ b=true := by cases a <;> cases b <;> simp_all
  rw [r.1,r.2,clean,baseKey,alternate]
  apply Duet.eq_cfg
  rcases (show j%2=0 ∨ j%2=1 by omega) with l|l <;> rw [l] <;> decide +kernel

theorem rhythm (n : Nat) (h : active a b j) :
    stamp (j+1)=stamp j+wait (run (board n a b) (stamp j) 2) := by
  rw [sync n h,stamp,stamp,wait]
  split <;> simp_all only [decide_eq_true_eq] <;> omega

theorem transition (n : Nat) (h : active a b (j+1)) :
    sample n a b (j+1)=CTS.next (sample n a b j) := by
  rw [reads n h,reads n (show active a b j from fun i l => h i (by omega))]
  exact Duet.advance ..

theorem empty (n : Nat) (q : a=true ∨ b=false) :
    let j := Duet.commands a b
    CTS.halted (sample n a b j) ∧ stamp j<stop n ∧
    (∀ i<j,¬CTS.halted (sample n a b i)) := by
  have h : active a b (Duet.commands a b) := (Duet.stopped q).1
  refine ⟨?_,by have := (stamp_bounds h q).2;unfold stop;omega,?_⟩
  · rw [reads n h];exact (Duet.stopped q).2.1
  intro i l
  rw [reads n (show active a b i from fun k m => h k (by omega))]
  exact h i l

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift
