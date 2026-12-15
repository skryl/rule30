import Rule30.QuickStopShelfSimulation
import Rule30.QuickStopShelfReject

/-! A five-command prefix, then any number of live commands
or exhaustion. The receipt at site three is unique, and all
later productive writes on the miss branch are silent. -/
namespace Rule30.Quick.Stop.Free.Port.Shelf
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)

variable (s : Tape)

theorem outerReport (i : Nat) : Binary.Report (outerClock s) [0,2] 0 i 0 ↔
    target.marked (current s i) :=
  (Binary.markedStep (outerClock s) (p:=target) (loaded s) (Binary.start _ (w:=tape s) rfl) i).symm

theorem firstReport :
    (∀ i<stop s,¬Binary.Report (outerClock s) [0,2] 0 i 0) ∧
    (Binary.Report (outerClock s) [0,2] 0 (stop s) 0 ↔ hot s=true) ∧
    ((∃ i,Binary.Report (outerClock s) [0,2] 0 i 0) ↔ ¬recovers (start s)) ∧
    ((∃ i,Binary.Report (outerClock s) [0,2] 0 i 0) ↔ alarm.eventually (start s)) := by
  have f := (outerReport s (stop s)).trans (boundary s).1
  have g : (∃ i,Binary.Report (outerClock s) [0,2] 0 i 0) ↔ hot s=true := by
    refine ⟨?_,fun b => ⟨_,f.mpr b⟩⟩
    rintro ⟨i,e⟩
    cases h : hot s
    · exact False.elim (silent s h i ((outerReport s i).mp e))
    rfl
  exact ⟨fun i l h => (prior s (.inl l)).2 ((outerReport s i).mp h),f,
    g.trans (live s).symm,g.trans (eventual s).symm⟩

theorem dual {i : Nat} (g : i≤stop s) :
    let x := frame (start s) (stamp s i)
    (∀ d,Binary.Move (outerClock s) [0,2] x d ↔ Binary.Move (inner s) [0,2] x d) ∧
    (Binary.Mark (inner s) [0,2] 0 x ↔ i=stop s ∧ hot s=true) ∧
    stamp s i<11*count s := by
  have h := earlyBound s g
  have r := bounds s
  have e := header s (stamp s i) (by omega)
  dsimp only
  refine ⟨?_,?_,by omega⟩
  · intro d
    unfold Binary.Move
    refine exists_congr fun k => exists_congr fun b => exists_congr fun v =>
      and_congr ((parse s i g k _).2.trans (parse s i g k _).1.symm) ?_
    change (d=Binary.wait (outerClock s) [0,2] _ k b v) ↔ d=Binary.wait (inner s) [0,2] _ k b v
    simp only [Binary.wait,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.zero_add,e.1,e.2]
  rw [(mark s i g).1]
  rcases Nat.lt_or_eq_of_le g with l|rfl
  · exact iff_of_false (prior s (.inl l)).2 (fun u => Nat.ne_of_lt l u.1)
  simp only [true_and]
  exact (boundary s).1

theorem commands (i : Nat) (g : Can s (i+1)) :
    let q := outerClock s
    let u := stamp s i
    let v := stamp s (i+1)
    let x := frame (start s) u
    Binary.parse q 2 x i (current s i).tape=true ∧
      (∀ d,Binary.Move q [0,2] x d ↔ d=v-u) ∧ 0<v-u := by
  obtain ⟨_,p,t,l,r,y,_⟩ := Binary.move (loaded s) rfl (liveTo s g)
  dsimp only
  rw [←actual,stamp,←y,Nat.add_sub_cancel_left]
  exact ⟨p,r,l⟩

theorem writes (g : busy s=true) (n : Nat) :
    let q := outerClock s
    ∃ i,n<i ∧ n<stamp s i ∧
      ∃ w,(current s i).phase.val=1 ∧ (current s i).tape=true::w ∧
        (current s (i+1)).tape=w++[true,false] ∧
        Binary.parse q 2 (frame (start s) (stamp s i)) i (true::w)=true ∧
        (∀ d,Binary.Move q [0,2] (frame (start s) (stamp s i)) d ↔
          d=stamp s (i+1)-stamp s i) ∧
        run (start s) (stamp s i) 3=idle (stamp s i) ∧
        ¬Binary.Report q [0,2] 0 i 0 := by
  have l (i : Nat) : i≤stamp s i := by
    induction i with
    | zero => omega
    | succ i ih => exact Nat.lt_of_le_of_lt ih (earlier s (Nat.lt_succ_self i) (busyCan g _))
  obtain ⟨i,a,w,p,v,t⟩ := more s g (n+1)
  obtain ⟨b,r,_⟩ := commands s i (busyCan g _)
  simp [busy] at g
  rw [v] at b
  exact ⟨i,a,Nat.lt_of_lt_of_le a (l i),w,p,v,t,b,r,negative s g.1 _,
    fun e => silent s g.1 i ((outerReport s i).mp e)⟩

def Trial (k t : Nat) (i : Int) (b : Bool) :=
  k≤stop s ∧ stamp s k=t ∧ i=(inner s).tap (k+1)+↑t ∧ run (start s) t i=b

private theorem trial {s : Tape} {k t : Nat} {i : Int} {b : Bool}
    (a : k≤stop s) (h : 3*(2^k-1)=t) (e : (54:Int)+↑(Pairs.shift k)+↑t=i)
    (f : (walk (word s.h) t).testBit (Pairs.shift k)=b) : Trial s k t i b := by
  have y := Nat.le_trans a (bound s)
  have z := earlyBound s a
  rw [early s a,h] at z
  refine ⟨a,(early _ a).trans h,?_,?_⟩
  · rw [taps s k (by omega),e]
  rw [←e,←f]
  have l : Pairs.shift k≤33 := by unfold Pairs.shift;split <;> decide
  have m := close s t (by omega) (54+↑(Pairs.shift k)) (by omega)
  rw [Fast.Clock.row,show (inner s).P=1 from rfl,Nat.one_mul] at m
  exact m.trans ((upper s.h).run t (Pairs.shift k))

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

theorem cells (a b c : Bool) (w : Word) :
    Trial ⟨⟨a,b,c⟩,w⟩ 0 0 87 a ∧
    Trial ⟨⟨false,b,c⟩,w⟩ 2 9 93 (!b) ∧
    Trial ⟨⟨false,false,c⟩,w⟩ 4 45 126 c := by
  refine ⟨trial (Nat.zero_le _) rfl rfl ?_,trial ?_ rfl rfl ?_,trial ?_ rfl rfl ?_⟩
  all_goals cases a <;> cases b <;> cases c
  all_goals try dsimp only [stop]
  all_goals decide +kernel

end Rule30.Quick.Stop.Free.Port.Shelf
