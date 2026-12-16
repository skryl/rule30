import Rule30.QueueVetoGeneratedAlarm

/-! The first symbol of a generated tape is tested after an
unbounded number of prior cyclic-tag commands. One outcome drains.
The other keeps regenerating a token forever. -/
namespace Rule30.QueueVeto.Generated
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)

variable (k : Nat) (b : Bool)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

variable (n : Nat)

def token : Word := [true,false,false]
def zeros (m : Nat) : Word := List.replicate (3*m) false
def program : CTS.Program :=
  ⟨3,by decide,fun i => if i.val=0 then token else if i.val=1 then zeros 100 else []⟩

def input := b::true::(zeros n++[true])
def count := 3*n+3
def output := (if b then token else [])++zeros 100
def first (w : Word) := CTS.initial program w
def third (w : Word) : CTS.Config program := ⟨⟨2,by decide⟩,w⟩
def current := state program (input b n)

theorem length : (input b n).length=count n := by
  simp only [input,count,List.length_cons,List.length_append,zeros,List.length_replicate]
  rfl

private theorem grow (m : Nat) :
    zeros (m+1)=false::false::false::zeros m := by
  rw [zeros,zeros,Nat.mul_succ,List.replicate_succ,List.replicate_succ,List.replicate_succ]

private theorem sweep (m : Nat) (w : Word) (p : Fin program.size) :
    iterateSource CTS.next (⟨p,zeros m++w⟩ : CTS.Config program) (3*m)=⟨p,w⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [grow,Nat.mul_succ,Nat.add_comm (3*m),plus]
    have e : (⟨(((p.val+1)%program.size+1)%program.size+1)%program.size,
        Nat.mod_lt _ program.positive⟩ : Fin program.size)=p := by
      apply Fin.ext
      have h : p.val<3 := p.isLt
      change (((p.val+1)%3+1)%3+1)%3=p.val
      omega
    change iterateSource CTS.next
      ⟨⟨(((p.val+1)%program.size+1)%program.size+1)%program.size,
        Nat.mod_lt _ program.positive⟩,zeros m++w⟩ (3*m)=_
    rw [e]
    exact ih

theorem supplied : current b n 2=third (zeros n++(true::output b)) := by
  cases b <;> simp [current,state,input,iterateSource,CTS.next,CTS.initial,program,
    third,output,List.append_assoc]

theorem generated : current b n (count n)=first (output b) := by
  rw [show count n=2+(3*n+1) by unfold count;omega,current,state,plus]
  change iterateSource CTS.next (current b n 2) (3*n+1)=_
  rw [supplied,third,plus,sweep]
  simp [iterateSource,CTS.next,program,first,CTS.initial]

theorem head : (current b n (count n)).tape.head?=some b := by
  rw [generated]
  cases b <;> rfl

private theorem permanent {s : CTS.Config program} {i j : Nat} (l : i≤j)
    (h : CTS.halted (iterateSource CTS.next s i)) :
    CTS.halted (iterateSource CTS.next s j) := by
  rw [show j=i+(j-i) by omega,plus]
  generalize e : iterateSource CTS.next s i=v at *
  have u : CTS.next v=v := by
    cases v with
    | mk p w =>
      change w=[] at h
      rw [h]
      rfl
  induction (j-i) with
  | zero => exact h
  | succ t ih => rw [iterateSource,u];exact ih

theorem alive : live program (input b n) (count n+1) := by
  intro i l h
  have z : CTS.halted (current b n (count n)) := permanent (Nat.le_of_lt_succ l) h
  have a := head b n
  rw [show (current b n (count n)).tape=[] from z] at a
  contradiction

theorem drained : CTS.halted (current false n (count n+300)) := by
  rw [current,state,plus]
  change CTS.halted (iterateSource CTS.next (current false n (count n)) 300)
  rw [generated]
  have a := sweep 100 [] (first []).phase
  rw [List.append_nil] at a
  change CTS.halted (iterateSource CTS.next ⟨(first []).phase,zeros 100⟩ (3*100))
  rw [a]
  rfl

theorem kept : current true n (count n+303)=first token := by
  rw [current,state,plus]
  change iterateSource CTS.next (current true n (count n)) 303=_
  rw [generated,show 303=3+3*100 by decide,plus]
  have a : iterateSource CTS.next (first (output true)) 3=first (zeros 100++token) := by
    simp [iterateSource,first,output,program,token,CTS.initial,CTS.next]
  rw [a]
  exact sweep 100 token (first []).phase

theorem cycles (m : Nat) : current true n (count n+303+3*m)=first token := by
  induction m with
  | zero => exact kept n
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,current,state,plus]
    change iterateSource CTS.next (current true n (count n+303+3*m)) 3=_
    rw [ih]
    rfl

theorem productive (i : Nat) : ¬CTS.halted (current true n i) := by
  intro h
  have a : CTS.halted (current true n (count n+303+3*i)) :=
    permanent (by omega) h
  rw [cycles] at a
  exact List.cons_ne_nil _ _ a

theorem halting : Halts CTS.next CTS.halted (first (input b n)) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,drained n⟩ rfl
  exact iff_of_false (fun ⟨i,h⟩ => productive n i h) (by decide)

end Rule30.QueueVeto.Generated
