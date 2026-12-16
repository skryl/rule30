import Rule30.ForwardLoomBobbinRaceWrite

/-! A fixed suffix makes the comparison decisive. A diagnostic edit
changes only a 3 produced on a later pass. The original empties at a
specific command, while the edited queue reaches permanent survival. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Race
open HiddenTile.Ivy.Fifo (Word line table)

def target : Tape := [2,2,2,2]
def focus (b : Bool) : Word := children (pairs b ++ lift 1 target)
def mute : Word := (focus true).set 13 false

def setup (i j n : Nat) := pack (writer n (race i j) target)
def date (i j n : Nat) := stamp (setup i j n) (2+(n+3))

theorem arrive (i j n : Nat) (a : 2*i+3≤n) (b : 2*j+4≤n) :
    phase (date i j n)=0 ∧
    line source (setup i j n) (date i j n)=focus (decide (i≤j)) := by
  have e := recorded (produce (compare _ _ _ a b) target)
  have h : read (setup i j n) (stamp (setup i j n) (2+(n+2)))=
      ⟨0,pairs (decide (i≤j)) ++ lift 1 target⟩ := e
  rw [date,show 2+(n+3)=2+(n+2)+1 by omega,stamp,produced,h]
  refine ⟨?_,rfl⟩
  rw [←scan.write]
  exact congrArg State.write h

theorem restart (w : Word) (t : Nat) (p : phase t=0) (k : Nat) :
    line source w (t+k)=line source (line source w t) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have a : table source (t+k)=table source k := by
      have h : t%5=0 := congrArg Fin.val p
      change [P,Y,X,[false],Z][(t+k)%5]! = [P,Y,X,[false],Z][k%5]!
      rw [Nat.add_mod,h,Nat.zero_add,Nat.mod_mod]
    rw [←Nat.add_assoc,HiddenTile.Ivy.Fifo.tick,HiddenTile.Ivy.Fifo.tick,ih,a]

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem readFocus :
    scan 0 (focus true)=⟨0,[1,2,3,4,0,2,2,2,2]⟩ ∧
    scan 0 (focus false)=⟨0,[2,2,2,2]⟩ ∧
    scan 0 mute=⟨0,[1,2,4,0,2,2,2,2]⟩ := by decide +kernel

theorem single :
    (focus true).length=50 ∧ (focus false).length=20 ∧ mute.length=50 ∧
    (focus true)[13]?=some true ∧ mute[13]?=some false ∧
    ∀k : Nat,k≠13 → mute[k]?=(focus true)[k]? := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  intro k h
  simp [mute,List.getElem?_set,Ne.symm h,h]

theorem different :
    turns (scan 0 (focus true)) 1=⟨1,[2,1,3,4,1,2,2,2,2]⟩ ∧
    turns (scan 0 mute) 1=⟨0,[2,1,2,3,0,1,1,1,1]⟩ := by
  rw [readFocus.1,readFocus.2.2]
  exact ⟨rfl,rfl⟩

theorem successEnds :
    line source (focus true) 238=[false] ∧ line source (focus true) 239=[] := by
  decide +kernel

theorem success (t : Nat) : line source (focus true) t=[] ↔ 239≤t := by
  constructor
  · intro e
    apply Nat.le_of_not_gt
    intro h
    have g := blank _ _ (238-t) e
    rw [Nat.add_sub_of_le (by omega),successEnds.1] at g
    contradiction
  intro h
  have e := blank _ _ (t-239) successEnds.2
  rwa [Nat.add_sub_of_le h] at e

theorem permanent {w : Word} {n : Nat} {v : Tape}
    (g : turns (scan 0 w) n=⟨4,v⟩) (h : Depth.Open v) (t : Nat) :
    line source w t≠[] := by
  intro e
  have f := (Depth.drop _ n).mp ((halt w).mp ⟨t,e⟩)
  rw [g] at f
  obtain ⟨m,b⟩ := f
  exact Depth.survives _ h m b

theorem quietCycle (t : Nat) :
    line source (focus false) (40+t)=line source (focus false) t := by
  rw [restart _ 40 (by decide),show line source (focus false) 40=focus false by decide +kernel]

theorem quiet (t : Nat) : line source (focus false) t≠[] := by
  intro e
  obtain ⟨m,h⟩ := (halt _).mp ⟨t,e⟩
  rw [readFocus.2.1] at h
  have u (n : Nat) : turns ⟨0,[2,2,2,2]⟩ (2*n)=⟨0,[2,2,2,2]⟩ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ,turns.add,ih];rfl
  rw [show m=2*(m/2)+m%2 by omega,turns.add,u] at h
  rcases (show m%2=0 ∨ m%2=1 by omega) with d|d <;> rw [d] at h <;> contradiction

theorem veto (t : Nat) : line source mute t≠[] := by
  apply permanent (n:=8) (v:=[4])
  · rw [readFocus.2.2];decide +kernel
  · unfold Depth.Open;decide

theorem terminal (i j n : Nat) (a : 2*i+3≤n) (b : 2*j+4≤n) (t : Nat) :
    line source (setup i j n) t=[] ↔ i≤j ∧ date i j n+239≤t := by
  obtain ⟨p,h⟩ := arrive i j n a b
  by_cases e : t≤date i j n
  · refine iff_of_false ?_ (by omega)
    intro g
    have f := blank _ _ (date i j n-t) g
    rw [Nat.add_sub_of_le e,h] at f
    have ne : ∀b : Bool,focus b≠[] := by decide
    exact ne _ f
  have r := restart (setup i j n) _ p (t-date i j n)
  rw [Nat.add_sub_of_le (by omega),h] at r
  rw [r]
  by_cases c : i≤j
  · rw [decide_eq_true c,success]
    omega
  rw [decide_eq_false c]
  exact iff_of_false (quiet _) (by omega)

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Race
