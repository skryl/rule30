import Rule30.CanalBallotGateRelay

/-! A complete cyclic-tag reading and the one-site empty alarm.
After command nine the tape is read at the fixed origin, for all
remaining commands, including infinitely many in the negative case. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Gate.Tag

open Meter.Thirteen
open Meter.Thirteen.Cycle (slot date)
open Poll (post)
set_option Elab.async false

variable {a b u v : Bool} {n k : Nat} {y : Nat → Row}

theorem late (n : Nat) (y : Nat → Row) (l : 10≤k) :
    read n y k=later (y (offset n+Cycle.time k)) k := by
  simp only [read,time,tape,if_neg (show ¬k<8 by omega),
    if_neg (show k≠8 by omega),if_neg (show k≠9 by omega)]

theorem continueRead (n : Nat) (e : result a b u v=false) (l : 10≤k) :
    read n (stream (post n) a b u v) k=(Cycle.current (choice a b (u ^^ v)) k).tape := by
  let j := (k-8)/3
  obtain ⟨r,s,w,_⟩ := Cycle.clock j
  obtain ⟨p,q,m⟩ := Cycle.cycle ((positive a b u v).trans e) j
  have t : k=Cycle.turn j ∨ k=Cycle.turn j+1 ∨ k=Cycle.turn j+2 := by unfold Cycle.turn j;omega
  rw [late _ _ l]
  rcases t with g|g|g
  · have h := (silent n e (offset n+date j)).1.phase (u:=6)
      (by unfold offset date;omega)
    have c : stream (post n) a b u v (offset n+date j) (-3)=false := h 3
    have d : stream (post n) a b u v (offset n+date j) (-7)=true := h 7
    rw [g,r,p,later,show (Cycle.turn j-8)%3=0 by unfold Cycle.turn;omega]
    simp [slot,c,d,Cycle.solo]
  · obtain ⟨h,f,_⟩ := silent n e (offset n+(date j+5))
    have z := h.phase (u:=11) (by unfold date offset;omega)
    have c : stream (post n) a b u v (offset n+(date j+5)) 1=false :=
      Bool.eq_false_iff.mpr (fun g => f ⟨z.current,g⟩)
    have d : stream (post n) a b u v (offset n+(date j+5)) (-1)=true := z 1
    rw [g,s,q,later,show (Cycle.turn j+1-8)%3=1 by unfold Cycle.turn;omega]
    simp [slot,c,d,z.current,Cycle.pair]
    rfl
  have h := (silent n e (offset n+(date j+12))).1.phase (u:=5)
    (by unfold date offset;omega)
  have c : stream (post n) a b u v (offset n+(date j+12)) (-2)=true := h 2
  rw [g,w,m,later,show (Cycle.turn j+2-8)%3=2 by unfold Cycle.turn;omega]
  simp [c,Cycle.solo]

theorem haltRead (n : Nat) (e : result a b u v=true) (l : 10≤k) (g : k≤11) :
    read n (stream (post n) a b u v) k=(Cycle.current (choice a b (u ^^ v)) k).tape := by
  have p := (positive a b u v).trans e
  have r : choice a b (u ^^ v)=(true,true) := by
    revert p
    cases choice a b (u ^^ v) with
    | mk i j => cases i <;> cases j <;> decide
  obtain ⟨s,m⟩ := terminal n e
  rw [late _ _ l,r]
  rcases show k=10 ∨ k=11 by omega with h|h
  · rw [h,Cycle.terminal.2.2.1]
    exact s
  rw [h,Cycle.terminal.2.2.2]
  change slot (!(stream (post n) a b u v (offset n+21) (-3))) _=[]
  simp [slot,m.2.1]

def select (a b u v : Bool) (k : Nat) : Two.Data :=
  if k<8 then (!a,b) else if k=8 then choice a b u else choice a b (u ^^ v)

theorem display (n : Nat) (a b u v : Bool) (k : Nat)
    (h : Cycle.Covers (choice a b (u ^^ v)) k) :
    read n (stream (post n) a b u v) k=(Cycle.current (select a b u v k) k).tape := by
  rw [select]
  split
  · exact prefixRead (ready _ _ _) _ _ (by omega)
  split
  · rename_i g;rw [g];exact readEight (ready _ _ _) _ _
  by_cases r : k=9
  · rw [r];exact readNine (ready _ _ _) _ _
  cases e : result a b u v with
  | false => exact continueRead n e (by omega)
  | true =>
    rcases h with l|l
    · exact haltRead n e (by omega) l
    rw [positive,e] at l
    contradiction

theorem switches (n : Nat) (a b u v : Bool) :
    ((∃t,Cycle.alarm (stream (post n) a b u v) t) ↔ Cycle.halt (choice a b (u ^^ v))) ∧
    (Cycle.halt (choice a b (u ^^ v)) →
      Cycle.Miss (stream (post n) a b u v) (time n 11)) := by
  rw [Cycle.outcome,positive]
  cases e : result a b u v with
  | false => exact ⟨iff_of_false (fun ⟨t,h⟩ => (silent n e t).2.2 h) (by decide),
      fun l => by contradiction⟩
  | true =>
    have m := (terminal n e).2
    exact ⟨iff_of_true ⟨_,m.2.2.2.1⟩ rfl,fun _ => m⟩

/-- The ordinary trajectory has no interventions. All four inputs
share one layout and one increasing read schedule. -/
theorem simulation (n : Nat) (a b : Bool) :
    let y := run (board (post n) a b)
    (∀ k, Cycle.Covers (!a,b) k → read n y k=(Cycle.current (!a,b) k).tape) ∧
    ((∃t,Cycle.alarm y t) ↔ Cycle.halt (!a,b)) ∧
    (Cycle.halt (!a,b) → Cycle.Miss y (229+1677*n)) := by
  dsimp only
  have g := switches n a b false false
  rw [stream,genuine] at g
  refine ⟨?_,g.1,?_⟩
  · intro k h
    have r := display n a b false false k h
    rw [stream,genuine,show select a b false false k=(!a,b) by simp [select,choice]] at r
    exact r
  rw [show 229+1677*n=offset n+21 by unfold offset;omega]
  exact g.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Gate.Tag
