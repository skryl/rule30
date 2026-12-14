import Rule30.RecurrentAppendLive

/-!
A single change to either output at either visit. At the next
append location the complete legal packet is present. Its selector
is the low write from the preceding pair.
-/
namespace Rule30.Recurrent.Append
open Line

def testTime (b t : Bool) := 13*rounds b + whenHit b t

def testRow (x : Row) (b t v : Bool) := toggle (Ruler.frame x (testTime b t)) (slot b v)

def restore (z : Row) (b t : Bool) (d : Nat) : Row :=
  fun i => Ruler.frame z (13*d-testTime b t) (i-19*(d:Int))

theorem position (x : Row) (b t v : Bool) :
    testRow x b t v =
      fun j => strike (frame x (rounds b)) b t v
         (j-(-(19*(rounds b:Int))-(whenHit b t:Int))) := by
  funext j
  have a : Ruler.frame x (testTime b t) j =
      run (frame x (rounds b)) (whenHit b t)
        (j-(-(19*(rounds b:Int))-(whenHit b t:Int))) := by
    have u := frame_right x (rounds b) (whenHit b t) (j+19*(rounds b:Int))
    rw [show j+19*(rounds b:Int)-19*(rounds b:Int)=j by omega] at u
    rw [testTime,u,Ruler.frame]
    congr 1
    omega
  unfold testRow strike toggle slot
  rw [a]
  split <;> split <;> first | rfl | omega

theorem bounded (b t : Bool) : rounds b ≤ 87 ∧ whenHit b t ≤ 8 := by
  decide +revert +kernel

theorem resume_eq (x : Row) (b t v : Bool) (d : Nat) (room : 128 ≤ d) :
    restore (testRow x b t v) b t d =
      frame (resume (frame x (rounds b)) b t v) (d-rounds b-32) := by
  have a := bounded b t
  funext i
  rw [restore,position,Ruler.frame,translate]
  generalize frame x (rounds b) = y
  unfold frame resume
  rw [translate,← run_add]
  unfold testTime
  congr 1 <;> omega

theorem handoff {x : Row} {g : Bool} (h : Ready x (signal g))
    (b t v : Bool) (d : Nat) (room : 128 ≤ d) (off : d%8=4) :
    Ready (restore (testRow x b t v) b t d) (signal (!(g ^^ !v))) := by
  rw [resume_eq _ _ _ _ _ room]
  have a := bounded b t
  have u := (recover (b:=b) (g:=g) (h.after (rounds b)) t v).after (d-rounds b-32)
  have z : advance (phase b (g ^^ !v)) (d-rounds b-32) = signal (!(g ^^ !v)) := by
    cases e : g ^^ !v <;> apply Fin.ext <;> simp [phase,signal,phaseBit,advance] <;> omega
  rwa [z] at u

theorem outputs (x : Row) (b v w : Bool) :
    Ruler.frame (testRow x b false v) 1 (slot b w) =
      (Ruler.frame x (stop b) (slot b w) ^^ decide (w=v)) := by
  have eq : (slot b w = slot b v) ↔ w=v := by decide +revert +kernel
  have n1 : slot b w+1 ≠ slot b v := by decide +revert +kernel
  have n2 : slot b w+2 ≠ slot b v := by decide +revert +kernel
  rw [show stop b=testTime b false+1 by unfold stop testTime whenHit;simp [Nat.add_assoc],
    Ruler.add,testRow,Dual.next_site,Dual.next_site,toggle,toggle,toggle,if_neg n1,if_neg n2]
  by_cases q : w=v
  · rw [if_pos (eq.2 q),decide_eq_true q];simp
  · rw [if_neg (mt eq.1 q),decide_eq_false q,Bool.xor_false]

theorem selected_result {x : Row} {g : Bool} (h : Ready x (signal g)) (b t v : Bool) :
    Ruler.frame (testRow x b t v) (if t then 0 else 1) (slot b false) = !(g ^^ !v) := by
  have z := congrArg Prod.fst (second_visit h b)
  simp only [readout,result] at z
  cases t
  · simp only [Bool.false_eq_true,if_false,outputs,z]
    cases v <;> cases g <;> rfl
  · rw [if_pos rfl,Ruler.origin,testRow,toggle,
      show testTime b true=stop b by rfl,z]
    cases v
    · rw [if_pos rfl];simp
    · rw [if_neg (by cases b <;> decide)];simp

end Rule30.Recurrent.Append
