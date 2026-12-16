import Rule30.MovingReelClaspRun

/-!
An in-band header follows the winning test. It can be found
without knowing either register length. No earlier three-slot
window can imitate it.
-/
namespace Rule30.MovingReel.Clasp
open Ballot (seed Code Marked)
open Needle (word)

def seek : Code → Nat
  | [] => 0
  | x::u => if (x::u).take 3=header then 0 else seek u+1

variable {Q : Type}

theorem copies (b : Option Bool) (n : Nat) (v : Code)
    (a : v.take 2≠[some true,none]) :
    seek (List.replicate n b++v)=n+seek v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (b::(List.replicate n b++v)).take 3≠header := by
      cases n with
      | zero => simp [header,a]
      | succ n => rw [List.replicate_succ,List.cons_append];simp [header];intro h;rw [h];simp
    rw [List.replicate_succ,List.cons_append,seek,if_neg e,ih];omega

theorem blank (n : Nat) (v : Code) :
    seek (List.replicate n none++v)=n+seek v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,seek,if_neg (by simp [header]),ih];omega

theorem checkAt (b : Bool) (v : Code) : seek (some b::(header++v))=1 := by
  cases b <;> rfl

theorem isolate (s : Two.Config Q) (d n z : Bool) (v : Code) :
    seek (test d n z (word s)++(header++v))=(test d n z (word s)).length := by
  have a : (some z::(header++v)).take 2≠[some true,none] := by simp [header]
  cases d
  · rw [south]
    simp only [List.append_assoc,List.singleton_append,List.length_append,
      List.length_replicate,List.length_cons,List.length_nil,blank,copies _ _ _ a,checkAt]
  rw [east]
  have h : (List.replicate (2^s.y) none++some z::(header++v)).take 2≠[some true,none] := by
    cases 2^s.y with
    | zero => exact a
    | succ n => rw [List.replicate_succ,List.cons_append];simp
  rw [List.append_assoc,List.append_assoc,List.singleton_append,copies _ _ _ h,blank,checkAt]
  simp

theorem locate (p : Q → Two.Instr Q) (s : Two.Config Q) (v : Code) :
    seek (gate p (word s)++(header++v))=(gate p (word s)).length := by
  simp only [gate,Needle.pointer]
  cases p s.pc <;> exact isolate _ _ _ _ _

end Rule30.MovingReel.Clasp
