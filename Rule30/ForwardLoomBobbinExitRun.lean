import Rule30.ForwardLoomBobbinExitPath

/-! Run a counter frame for an arbitrary number of four-sweep rounds.
The suffix regenerates with one fewer key at each ordinary step. At
the last step it changes the next frame's phase from zero to one. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter.Exit
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def rounds (n : Nat) := 4*(n+1)
def index : Nat → Index
  | 0 => 0
  | m+1 => Ring.stage m
def gap (m : Nat) := decide (m=0)
def entry (i : Index) (r : Nat) : Digit := if r=0 then 1 else phi i
def script (u : Tape) : Index → Nat → Tape
  | _,0 => Exact.key 1 ⟨4,u⟩
  | i,r+1 => Exact.key (phi i) ⟨entry (i+1) r,script u (i+1) r⟩
def tail (n : Nat) (u : Tape) (m : Nat) :=
  children (script u (index m) (rounds n-m))
def word (n : Nat) (u : Tape) (a : Bool) := cell 0 true (a,true) ++ tail n u 0
def date (n : Nat) (u : Tape) : Nat → Nat
  | 0 => 0
  | m+1 => date n u m+(size (gap m)+(tail n u m).length)

theorem nextIndex (m : Nat) : index (m+1)=index m+1 := by cases m <;> rfl

theorem wrap (n : Nat) : index (rounds n)=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show rounds (n+1)=rounds n+4 by unfold rounds;omega]
    rw [nextIndex,nextIndex,nextIndex,nextIndex,ih]
    rfl

theorem key (p q : Digit) (v : Tape) :
    Part p (children (Exact.key p ⟨q,v⟩)) q (children v) := by
  have h := Exact.unlock p ⟨q,v⟩
  rw [send] at h
  constructor <;> rw [h]

theorem runs (n : Nat) (u : Tape) (a : Bool) (m : Nat) (h : m≤rounds n) :
    let w := word n u a
    let t := date n u m
    stamp w m=t ∧ phase t=entry (index m) (rounds n-m) ∧
    line source w t=cell (index m) (gap m) (a,true) ++ tail n u m := by
  dsimp only
  induction m with
  | zero =>
    rw [entry,if_neg (by unfold rounds;omega)]
    exact ⟨rfl,rfl,rfl⟩
  | succ m ih =>
    obtain ⟨t,p,v⟩ := ih (by omega)
    let r := rounds n-(m+1)
    have k : rounds n-m=r+1 := by unfold r;omega
    rw [k,entry,if_neg (Nat.succ_ne_zero _)] at p
    have e : Part (phi (index m)) (tail n u m) (entry (index (m+1)) r)
        (tail n u (m+1)) := by
      rw [tail,k,script,nextIndex,tail,nextIndex]
      exact key _ _ _
    have z := ((changes (index m) (gap m) (a,true)).join e).whole p v
    rw [List.length_append,cellLength,←nextIndex] at z
    refine ⟨?_,z⟩
    rw [stamp,t,v,List.length_append,cellLength,date]

theorem fourth (n : Nat) (u : Tape) (a : Bool) :
    let t := date n u (rounds n)
    let w := word n u a
    stamp w (rounds n)=t ∧ phase t=1 ∧
      line source w t=cell 0 false (a,true) ++ children (Exact.key 1 ⟨4,u⟩) := by
  have e := runs n u a (rounds n) (Nat.le_refl _)
  dsimp only [tail] at e
  rw [wrap,Nat.sub_self,show gap (rounds n)=false by
    simp [gap,rounds];omega] at e
  exact e

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter.Exit
