import Rule30.CopperGuardRetry

/-!
The first generated flag is on top at command 20. Every train
packet, including every packet the station misses, appends two
new flags. Both executions are live at all times.
-/
namespace Rule30.Copper.GuardRetry
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

set_option maxRecDepth 8192

theorem train (j : Nat) : current false (4*(5+j))=
    Siren.packet tag (5+j) (Siren.train (j+1)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [←Nat.add_assoc,Nat.mul_succ]
    change Siren.after (Siren.start tag (source false)) (4*(5+j)+4)=_
    rw [Siren.add _ (4*(5+j)),show Siren.after (Siren.start tag (source false)) (4*(5+j))=
      Siren.packet tag (5+j) (Siren.train (j+1)) from ih,Siren.more,Siren.cycle,
      Siren.rear (j+1),Siren.rear j,List.append_assoc]
    rfl

theorem quietCycle (j : Nat) : current true (20+8*j)=current true 20 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,current,state,plus]
    change iterateSource CTS.next (current true (20+8*j)) 8=_
    rw [ih];rfl

theorem copied (j : Nat) :
    (current false (4*(5+j))).tape=Siren.flag++Siren.render (Siren.train j) ∧
    (current false (4*(5+j)+2)).tape=
      true::false::(Siren.render (Siren.train j)++Siren.flag) ∧
    (current false (4*(5+j)+3)).tape=
      false::(Siren.render (Siren.train j)++Siren.flag++Siren.flag) := by
  have h := train j
  rw [Siren.more] at h
  have a (d : Nat) : current false (4*(5+j)+d)=
      Siren.after (Siren.packet tag (5+j) (none::Siren.train j)) d := by
    rw [←h,current,state,plus];rfl
  rw [h,a,a,Siren.duplicate,Siren.twice]
  refine ⟨rfl,rfl,?_⟩
  change false::Siren.render (Siren.train j++[none,none])=_
  rw [Siren.join,List.append_assoc]
  rfl

theorem loop (j : Nat) : (current true (20+8*j)).tape=[true,false,false,false] := by
  rw [quietCycle];rfl

private theorem frozen (s : CTS.Config program) (h : CTS.halted s) (i : Nat) :
    iterateSource CTS.next s i=s := by
  have e : CTS.next s=s := by
    cases s with
    | mk ph w =>
      change w=[] at h
      subst w;rfl
  induction i with
  | zero => rfl
  | succ i ih => rw [iterateSource,e,ih]

theorem active (b : Bool) (k : Nat) : live program (input b) k := by
  intro i _ a
  have h : current b (20+8*i)=current b i := by
    rw [show 20+8*i=i+(20+8*i-i) by omega,current,state,plus]
    exact frozen _ a _
  change (current b i).tape=[] at a
  rw [←h] at a
  cases b
  · rw [show 20+8*i=4*(5+2*i) by omega,(copied _).1] at a
    exact List.cons_ne_nil _ _ a
  rw [loop] at a
  contradiction

def skips (n : Nat) := 2+2*n
def count (n : Nat) := 4*(5+skips n)
def payload (n : Nat) := Siren.render (Siren.train (skips n))
theorem high (n : Nat) : (current true (count n)).tape=[true,false,false,false] := by
  rw [show count n=20+8*(n+1) by unfold count skips;omega,loop]
theorem low (n : Nat) : (current false (count n)).tape=Siren.flag++payload n :=
  (copied _).1

end Rule30.Copper.GuardRetry
