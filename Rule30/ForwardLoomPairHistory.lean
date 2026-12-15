import Rule30.ForwardLoomPairAlarm

/-! A parity test of all earlier writes. Each free slot-zero bit
may contribute an actual 00 appendant before the final 11. The
unmarked tapes subsequently cycle on a nonempty four-bit word. -/
namespace Rule30.ForwardLoom.PairRead
open CTS
open Switch (State)
open Rotor.Front.Pair.Compass.Queue.Flare

def frame (b : Bool) : Word := [b,false,false,false]
def frames (w : Word) := w.flatMap frame
def tailBits : Word := [false,true,false,false]
def tape (w : Word) := frames w ++ tailBits
def weight (w : Word) := w.count true

theorem size (w : Word) : (frames w).length=4*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [frames,List.flatMap_cons,List.length_append]
    change 4+(frames w).length=_
    rw [ih,List.length_cons]
    omega

theorem amount (w : Word) : (tape w).length=4*w.length+4 := by
  rw [tape,List.length_append,size];rfl

theorem zeroPhase (w : Word) : phase 0 (tape w)=0 := by
  apply Fin.ext
  dsimp only [phase]
  rw [amount]
  simp

theorem earlier (w z : Word) :
    direct 0 (frames w++z)=direct 0 z ∧
    expand (writes 0 (frames w++z))=copies zero (weight w)++expand (writes 0 z) := by
  induction w with
  | nil => simp [frames,weight,copies]
  | cons b w ih =>
    have h : (0:Phase)+1+1+1+1=0 := by decide
    have e : (0:Phase)+1+1+1=3 := by decide
    have d : (0:Phase)+1+1=2 := by decide
    have t : (0:Phase)+1=1 := by decide
    cases b <;> simp [frames,frame,direct,writes,chunk,expand,h,e,d,t,weight,List.count_cons,
      copies,zero,pair] at ih ⊢ <;> exact ih

theorem projected (w : Word) :
    Reach 0 (tape w) ↔ Reach 0 (copies zero (weight w)++one) := by
  have a := sweep 0 (tape w) []
  rw [List.append_nil,List.nil_append,zeroPhase,tape,(earlier w tailBits).1,
    (earlier w tailBits).2] at a
  rw [tape,a]
  rw [show direct 0 tailBits=false from rfl,Bool.false_eq_true,false_or];rfl

theorem consume (p : Phase) (w z : Word) :
    iterateSource next (cfg p (w++z)) w.length =
      cfg (phase p w) (z++expand (writes p w)) := by
  induction w generalizing p z with
  | nil =>
    have h : phase p []=p := by apply Fin.ext;dsimp [phase];omega
    simp [iterateSource,writes,h,expand]
  | cons b w ih =>
    have step : next (cfg p (b::(w++z)))=cfg (p+1) (w++(z++goal.emit p b)) := by
      rw [←List.append_assoc]
      cases b <;> simp [cfg,next,Plan.Target.emit] <;> first | rfl | exact ⟨rfl,rfl⟩
    rw [List.cons_append,List.length_cons,iterateSource,step,ih,move,output,writes]
    simp [expand,List.append_assoc]

theorem written (w : Word) :
    iterateSource next (CTS.initial prog (tape w)) (4*w.length+4)=
      cfg 0 (copies zero (weight w)++one) := by
  have h := consume 0 (tape w) []
  rw [amount,List.append_nil,List.nil_append,zeroPhase,tape,(earlier w tailBits).2] at h
  exact h

def slot (n : Nat) : Phase := if n%2=0 then 0 else 2

theorem skips (w : Word) (p : Phase) (n : Nat) :
    iterateSource next (cfg p (copies zero n++w)) (2*n)=cfg (p+slot n) w ∧
    (Reach p (copies zero n++w) ↔ Reach (p+slot n) w) := by
  induction n generalizing p with
  | zero => simp [slot,copies,iterateSource]
  | succ n ih =>
    have h : p+1+1+slot n=p+slot (n+1) := by
      apply Fin.ext
      simp only [slot,Fin.val_add]
      split <;> split <;> simp [show (2:Fin 4).val=2 by decide] <;> omega
    rw [←h,Nat.mul_succ,copies,List.append_assoc]
    constructor
    · exact (ih (p+1+1)).1
    simp only [zero,List.cons_append,List.nil_append,pop,Plan.Target.emit,ite_false,
      List.append_nil,Bool.false_eq_true,and_false,false_or]
    exact (ih _).2

def due (w : Word) := 4*w.length+4+2*weight w

theorem plus (s : Config prog) (n m : Nat) :
    iterateSource next s (n+m) = iterateSource next (iterateSource next s n) m := by
  induction n generalizing s with
  | zero => simp [iterateSource]
  | succ n ih => rw [Nat.succ_add,iterateSource];exact ih _

theorem exposed (w : Word) :
    iterateSource next (CTS.initial prog (tape w)) (due w)=cfg (slot (weight w)) one := by
  rw [due,plus,written,(skips _ _ _).1,Fin.zero_add]

theorem parity (w : Word) : marked (tape w) ↔ weight w%2=1 := by
  change Reach 0 (tape w) ↔ _
  rw [projected,(skips _ _ _).2,Fin.zero_add,slot]
  split
  · refine iff_of_false ?_ (by omega)
    rw [show one=[true,true] from rfl,pop]
    simp only [List.cons_append,List.nil_append,pop]
    simp [Plan.Target.emit,goal,prog]
    exact unmarked 0
  exact iff_of_true ⟨0,rfl,rfl⟩ (by omega)

theorem loop (w : Word) (h : weight w%2=0) :
    iterateSource next (CTS.initial prog (tape w)) (due w+2)=cycle 0 := by
  rw [plus,exposed,slot,if_pos h]
  rfl

theorem alarm (w : Word) :
    Prefix.alarm.eventually (row (tape w)) ↔ weight w%2=1 := by
  rw [exact,parity]

end Rule30.ForwardLoom.PairRead
