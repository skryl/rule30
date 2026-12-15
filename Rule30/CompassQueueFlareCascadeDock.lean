import Rule30.CompassQueueFlareDockRun
import Rule30.CompassQueueFlareCascadePair

/-! Two generations before the first marked launch. Each suffix
letter supplies the block 100 or 000. A common source index,
computed without the second input bit, serves the whole pair. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cascade.Docked
open Pulse (Word)
open CTS (Config initial next)
open Focus.Path (state plus elapsed)
open ForwardLoom.Switch.Cascade (program target)

def slots : Word → Word
  | [] => []
  | a::u => a::false::false::slots u

def input (u : Word) (b : Bool) := true::b::false::slots u
def weight (u : Word) := u.count true
def depth (u : Word) := 3*u.length+3
def index (u : Word) := depth u+3*weight u+11
def output (n : Nat) (b : Bool) :=
  if b then List.replicate (n+2) true else false::cycle n

variable (u : Word) (b : Bool)

theorem width : (slots u).length=3*u.length := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [slots,ih];omega

theorem size : (input u b).length=depth u := by simp [input,width,depth]

theorem emitted (j : Nat) (h : j%3=0) :
    packets j (slots u)=blocks (weight u) ∧ ¬Seen 2 j (slots u) := by
  induction u generalizing j with
  | nil => simp [slots,packets,Seen,weight,blocks]
  | cons a u ih =>
    obtain ⟨f,g⟩ := ih (j+3) (by omega)
    cases a <;> simp [slots,packets,picked,Seen,f,g,h,weight,List.count_cons,blocks]

def nextTape (n : Nat) (b : Bool) := if b then middle n else cycle n

theorem consume :
    Route (initial program (input u b)) (depth u) (row 0 (nextTape (weight u) b)) := by
  obtain ⟨a,g⟩ := emitted u 3 rfl
  have v := allOf 0 (input u b) (by simp [input,Seen,g])
  have h : packets 0 (input u b)=nextTape (weight u) b := by
    cases b <;> simp [input,packets,picked,a,nextTape,cycle,blocks,middle]
  rw [size,h,modRow (i:=0+depth u) (j:=0) _ (by unfold depth;omega)] at v
  exact v

theorem lastSeven (n : Nat) :
    Route (row 1 (finish (n+2))) 7 (row 2 (output (n+2) true)) := by
  let w : Word := [true,false,false,true,false,false,true]
  have g : ¬Seen 2 1 w := by simp [Seen,w]
  have h := route 1 w (true::List.replicate n true) g
  have l : w++true::List.replicate n true=finish (n+2) := by
    simp [finish,w,blocks,List.replicate_succ]
  have d : true::List.replicate n true++packets 1 w=output (n+2) true := by
    change (true::List.replicate n true)++[true,true,true]=List.replicate (n+4) true
    have k (m : Nat) :
        List.replicate m true++[true,true,true]=List.replicate (m+3) true := by
      induction m with
      | zero => rfl
      | succ m ih => rw [List.replicate_succ,List.cons_append,ih];exact List.replicate_succ.symm
    exact k (n+1)
  rw [l,d,modRow (i:=1+w.length) (j:=2) _ (by unfold w;decide)] at h
  exact h

theorem repeated (n : Nat) :
    Route (row 0 (cycle n)) (3*n+11) (row 2 (output n false)) := by
  refine ⟨?_,fun j _ y => unmarked n ⟨j,y⟩⟩
  change iterateSource next (initial program (cycle n)) _=_
  rw [show 3*n+11=3*(n+3)+2 by omega,plus,
    show iterateSource next _ _=_ from (forever n (n+3)).1]
  change iterateSource next (row 0 (true::false::false::blocks n)) 2=_
  simp only [iterateSource,nextRow,List.cons_append]
  simp [picked,rotate,output,cycle]

theorem ending (h : 2≤weight u) :
    Route (initial program (input u b)) (index u) (row 2 (output (weight u) b)) := by
  rw [index,Nat.add_assoc]
  apply (consume u b).then
  cases b
  · exact repeated _
  obtain ⟨n,p⟩ := Nat.exists_eq_add_of_le h
  rw [p,Nat.add_comm 2,show 3*(n+2)+11=3*(n+2)+4+7 by omega]
  exact (secondPass _).then (lastSeven n)

theorem present (n : Nat) : (output n b).head?=some b := by cases b <;> rfl

theorem path (h : 2≤weight u) : Couple.Path target (input u b) (index u) := by
  obtain ⟨p,g⟩ := ending u b h
  intro i l
  refine ⟨?_,g i l⟩
  intro e
  have d (s : Config program) (z : CTS.halted s) (k : Nat) :
      iterateSource next s k=s := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterateSource,show next s=s by rw [next,z],ih]
  change CTS.halted (iterateSource next (initial program (input u b)) i) at e
  rw [show index u=i+(index u-i) by omega,plus,d _ e] at p
  have y := congrArg (fun s : Config program => s.tape.head?) p
  change (iterateSource next (initial program (input u b)) i).tape.head?=
    (output (weight u) b).head? at y
  rw [e,present] at y
  contradiction

theorem test (h : 2≤weight u) :
    target.marked (state program (input u b) (index u)) ↔ b=true := by
  rw [state,(ending u b h).1,Plan.Target.marked]
  change (_ ∧ (output (weight u) b).head?=some true) ↔ _
  rw [present]
  exact ⟨fun z => Option.some.inj z.2,fun z => ⟨rfl,congrArg some z⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cascade.Docked
