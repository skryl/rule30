import Rule30.CanalBallotTrainClock

/-! Commands 8 and 9 are now read at the stationary receiver, after
an arbitrary number of relays. They remain independently causal.
The one-site alarm is observed at every tick, with no time input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Train

open Meter.Thirteen
open Poll (post)
set_option Elab.async false

def time (n k : Nat) :=
  if k=8 then lead n+63 else if k=9 then lead n+86 else Gate.Tag.time n k

def read (n : Nat) (y : Nat → Row) (k : Nat) :=
  if k=8 then Gate.Tag.eighth (y (time n k)) 0
  else if k=9 then Gate.Tag.ninth (y (time n k)) 0
  else Gate.Tag.read n y k

variable {a b u v : Bool} {n k : Nat}

theorem increasing (n k : Nat) : time n k<time n (k+1) := by
  by_cases q : k=7 ∨ k=8 ∨ k=9
  · rcases q with h|h|h <;> rw [h]
    · change 7<lead n+63;omega
    · change lead n+63<lead n+86;omega
    change lead n+86<Gate.Tag.offset n+20
    unfold lead Gate.Tag.offset
    omega
  rw [time,if_neg (by omega),if_neg (by omega),time,if_neg (by omega),if_neg (by omega)]
  exact Gate.Tag.increasing n k

theorem continuing (l : 0<n) (m : SingleEdit u v)
    (e : Gate.result a b u v=false) (g : 10≤k) :
    Gate.Tag.read n (movie n a b u v) k=
      (Cycle.current (Gate.Tag.choice a b (u ^^ v)) k).tape := by
  let j := (k-8)/3
  obtain ⟨r,s,w,_⟩ := Cycle.clock j
  obtain ⟨p,q,z⟩ := Cycle.cycle ((Gate.Tag.positive a b u v).trans e) j
  have t : k=Cycle.turn j ∨ k=Cycle.turn j+1 ∨ k=Cycle.turn j+2 := by
    unfold Cycle.turn j;omega
  have h (i : Nat) : Lower (movie n a b u v i) 0 (11+i) :=
    onClock (fun k _ => dark l m e k)
  rw [Gate.Tag.late _ _ g]
  rcases t with f|f|f
  · have a0 := (h (Gate.Tag.offset n+Cycle.date j)).phase (u:=6)
      (by unfold Gate.Tag.offset Cycle.date;omega)
    have c : movie n a b u v (Gate.Tag.offset n+Cycle.date j) (-3)=false := a0 3
    have d : movie n a b u v (Gate.Tag.offset n+Cycle.date j) (-7)=true := a0 7
    rw [f,r,p,Gate.Tag.later,show (Cycle.turn j-8)%3=0 by unfold Cycle.turn;omega]
    simp [Cycle.slot,c,d,Cycle.solo]
  · have a1 := (h (Gate.Tag.offset n+(Cycle.date j+5))).phase (u:=11)
      (by unfold Gate.Tag.offset Cycle.date;omega)
    have c : movie n a b u v (Gate.Tag.offset n+(Cycle.date j+5)) 1=false :=
      Bool.eq_false_iff.mpr (fun g => dark l m e _ ⟨a1.current,g⟩)
    have d : movie n a b u v (Gate.Tag.offset n+(Cycle.date j+5)) (-1)=true := a1 1
    rw [f,s,q,Gate.Tag.later,show (Cycle.turn j+1-8)%3=1 by unfold Cycle.turn;omega]
    simp [Cycle.slot,c,d,a1.current,Cycle.pair]
    rfl
  have a2 := (h (Gate.Tag.offset n+(Cycle.date j+12))).phase (u:=5)
    (by unfold Gate.Tag.offset Cycle.date;omega)
  have c : movie n a b u v (Gate.Tag.offset n+(Cycle.date j+12)) (-2)=true := a2 2
  rw [f,w,z,Gate.Tag.later,show (Cycle.turn j+2-8)%3=2 by unfold Cycle.turn;omega]
  simp [c,Cycle.solo]

theorem ending (l : 0<n) (m : SingleEdit u v)
    (e : Gate.result a b u v=true) (g : 10≤k) (q : k≤11) :
    Gate.Tag.read n (movie n a b u v) k=
      (Cycle.current (Gate.Tag.choice a b (u ^^ v)) k).tape := by
  have p := (Gate.Tag.positive a b u v).trans e
  have r : Gate.Tag.choice a b (u ^^ v)=(true,true) := by
    revert p
    cases Gate.Tag.choice a b (u ^^ v) with
    | mk i j => cases i <;> cases j <;> decide
  obtain ⟨s,c⟩ := terminal l m e
  rw [Gate.Tag.late _ _ g,r]
  rcases show k=10 ∨ k=11 by omega with h|h
  · rw [h,Cycle.terminal.2.2.1]
    exact s
  rw [h,Cycle.terminal.2.2.2]
  change Cycle.slot (!(movie n a b u v (Gate.Tag.offset n+21) (-3))) _=[]
  simp [Cycle.slot,c.2.1]

theorem display (l : 0<n) (a b : Bool) (m : SingleEdit u v) (k : Nat)
    (h : Cycle.Covers (Gate.Tag.choice a b (u ^^ v)) k) :
    read n (movie n a b u v) k=(Cycle.current (Gate.Tag.select a b u v k) k).tape := by
  have g := window l a b m
  by_cases z : k=8
  · rw [z]
    change Gate.Tag.eighth (movie n a b u v (lead n+63)) 0=_
    rw [inside,g.eight]
    cases a <;> cases b <;> cases u <;> cases v <;> rfl
  by_cases r : k=9
  · rw [r]
    change Gate.Tag.ninth (movie n a b u v (lead n+86)) 0=_
    rw [inside,g.nine]
    cases a <;> cases b <;> cases u <;> cases v <;> rfl
  rw [read,if_neg z,if_neg r,Gate.Tag.select]
  split
  · rename_i q
    have f := Gate.Tag.prefixRead (Gate.ready (post n) a b) false false q
    rw [Gate.genuine,Gate.Tag.read,Gate.Tag.time,if_pos q] at f
    rw [Gate.Tag.read,Gate.Tag.time,if_pos q,starts _ _ _ _ (by unfold lead;omega)]
    exact f
  cases e : Gate.result a b u v with
  | false => exact continuing l m e (by omega)
  | true =>
    rcases h with d|d
    · exact ending l m e (by omega) d
    rw [Gate.Tag.positive,e] at d
    contradiction

theorem simulation (l : 0<n) (a b : Bool) :
    let y := run (source n a b)
    (∀k,Cycle.Covers (!a,b) k → read n y k=(Cycle.current (!a,b) k).tape) ∧
    ((∃t,Cycle.alarm y t) ↔ Cycle.halt (!a,b)) ∧
    (Cycle.halt (!a,b) → Cycle.Miss y (229+1677*n)) := by
  have m : SingleEdit false false := .inl rfl
  have g := outcome l a b m
  rw [ordinary,←Gate.Tag.positive,←Cycle.outcome] at g
  refine ⟨fun k h => ?_,g⟩
  have f := display l a b m k h
  rw [ordinary,show Gate.Tag.select a b false false k=(!a,b)
    by simp [Gate.Tag.select,Gate.Tag.choice]] at f
  exact f

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Train
