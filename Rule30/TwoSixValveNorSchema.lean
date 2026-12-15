import Rule30.TwoSixValveNorFrame

/-!
A fixed truth-table schema for one step. Besides control and
low digit, each output formula reads only three adjacent digits.
As the registers grow, the number of input variables per formula
stays constant for each fixed table size. The table *contents*
are ordinary input variables.
-/
namespace Rule30.Two.Six.Valve.Nor.Register
open Arithmetic (Tape)
open Ray (Table Label)
open Log (Entry)
variable {m i n k : Nat} {p : Table m} {a : Entry m}

def fan (m : Nat) := start m+12

def wire (m i k : Nat) :=
  let j := (i-start m)/3
  if k<start m+3 then k
  else if k<start m+6 then start m+3*(j-1)+(k-(start m+3))
  else if k<start m+9 then start m+3*j+(k-(start m+6))
  else start m+3*(j+1)+(k-(start m+9))

def logic (m i : Nat) (t : Tape) :=
  let p := Ray.ROM.decode t m
  let q := Ray.ROM.takeLabel (fun k => t (Ray.ROM.length m+k)) m
  let cmd := select q (read t (start m)) (p q)
  let j := (i-start m)/3
  let d := Six.gate cmd.2 (if j=0 then 0 else read t (start m+3))
    (read t (start m+6)) (read t (start m+9))
  frame p cmd.1 (fun _ => d) i

def layer (m n : Nat) : Layer := ⟨size m (n+1),fan m,wire m,logic m⟩

def source (p : Table m) (a : Entry m) (i : Nat) :=
  clip (fan m) (fun k => record p a (wire m i k))

theorem left (p : Table m) (a : Entry m) (i : Nat) (l : k<start m+3) :
    source p a i k=record p a k := by
  rw [source,clip,if_pos (by unfold fan;omega),wire]
  simp only [if_pos l]

theorem recover (p : Table m) (a : Entry m) (i : Nat) :
    Ray.ROM.decode (source p a i) m=p := by
  apply Ray.ROM.recover
  intro k l
  exact (left p a i (by unfold start alarm;omega)).trans (rom p a l)

theorem label (p : Table m) (a : Entry m) (i : Nat) :
    Ray.ROM.takeLabel (fun k => source p a i (Ray.ROM.length m+k)) m=a.1 := by
  apply Ray.ROM.take_eq
  intro k l
  exact (left p a i (by unfold start alarm;omega)).trans (pointer p a l)

theorem neighborhood (p : Table m) (a : Entry m) (i : Nat) (g : Allowed a.2) :
    let j := (i-start m)/3
    read (source p a i) (start m)=data a.2 0 ∧
    read (source p a i) (start m+3)=data a.2 (j-1) ∧
    read (source p a i) (start m+6)=data a.2 j ∧
    read (source p a i) (start m+9)=data a.2 (j+1) := by
  refine ⟨triple p a _ _ g ?_,triple p a _ _ g ?_,triple p a _ _ g ?_,triple p a _ _ g ?_⟩
  all_goals
    intro k l
    rw [source,clip,if_pos (by unfold fan;omega)]
    apply congrArg (record p a)
    unfold wire
    dsimp only
    repeat' first | omega | split

theorem answer (p : Table m) (a : Entry m) (i : Nat) (g : Allowed a.2) :
    logic m i (source p a i)=record p (Finite.step p a) i := by
  obtain ⟨u,v,w,z⟩ := neighborhood p a i g
  have r (j : Nat) : (if j=0 then 0 else data a.2 (j-1))=below 0 a.2 j := by
    cases j <;> rfl
  simp only [logic,recover,label,u,v,w,z,r,record,Finite.step,frame,scanned]

theorem update (p : Table m) (a : Entry m) (g : Allowed a.2) :
    (layer m a.2.length).update (record p a)=record p (Finite.step p a) := by
  change clip (size m (a.2.length+1)) (fun i => logic m i (source p a i))=_
  have e : (Finite.step p a).2.length=a.2.length+1 := Six.length ..
  rw [show (fun i => logic m i (source p a i))=record p (Finite.step p a)
      from funext (fun i => answer p a i g),← e,clipped]

end Rule30.Two.Six.Valve.Nor.Register
