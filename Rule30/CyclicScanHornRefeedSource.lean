import Rule30.CyclicScanHornRefeedStage

/-! Two literal, partially processed FIFO states. After step 9 an unbounded prefix precedes the pending word. The returned head supplies the deletion that generates 0100 or no output, with an unbounded common residual prefix. -/
namespace Rule30.CyclicScan.Horn.Refeed
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
set_option Elab.async false

open Symbol

def inFront (p q : Nat) := [false,true,false] ++ (List.replicate (p+q) hold).flatMap bits
def backlog (p q : Nat) := [false,false,false] ++ (List.replicate (p+q+1) zero).flatMap bits
def result (a : Bool) := if a then bits right else []
def stateAt (p q : Nat) (a : Bool) (j : Nat) := source (input p q a true) (4*j+1)

theorem atFirst (p q : Nat) (a : Bool) :
    stateAt p q a 2=⟨⟨1,by decide⟩,inFront p q ++ bits (H a)⟩ := by
  rw [stateAt,later,groups,←line,two,
    show D true=hold by rfl,←List.append_assoc,←combine,←Nat.add_assoc,List.replicate_succ,
    List.cons_append,inFront]
  simp [start,CTS.initial,CTS.next,bits,List.append_assoc]
  rfl

theorem atLast (p q : Nat) (a : Bool) :
    stateAt p q a (second p q)=⟨⟨1,by decide⟩,backlog p q ++ result a⟩ := by
  rw [stateAt,later,groups,←line,(fifo _ _ _ _).2,blanks,if_pos rfl,
    ←combine,←Nat.add_assoc,backlog]
  cases a <;> simp [start,CTS.initial,CTS.next,H,bits,result,program,List.append_assoc]

theorem sourceRead (p q : Nat) (a : Bool) :
    (source (input p q a true) (4*second p q)).tape=a::backlog p q ∧
    line p q a true (second p q+1)=List.replicate (p+q+1) zero ++ keep a := by
  constructor
  · rw [groups,←line,(fifo _ _ _ _).2,blanks,if_pos rfl,←combine,←Nat.add_assoc,backlog]
    cases a <;> rfl
  rw [waiting,count,if_pos rfl,Nat.add_assoc]

theorem emits (p q : Nat) (a : Bool) :
    (CTS.next (source (input p q a true) (4*second p q))).tape=backlog p q ++ result a := by
  rw [←later]
  exact congrArg CTS.Config.tape (atLast p q a)

theorem sizes (p q : Nat) :
    (inFront p q).length=3+4*(p+q) ∧ (backlog p q).length=3+4*(p+q+1) := by
  have k (n : Nat) (s : Symbol) : ((List.replicate n s).flatMap bits).length=4*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.flatMap_cons,List.length_append,ih,
        show (bits s).length=4 by cases s <;> rfl,Nat.mul_succ,Nat.add_comm]
  simp [inFront,backlog,k]
  omega

end Rule30.CyclicScan.Horn.Refeed
