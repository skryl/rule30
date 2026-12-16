import Rule30.CanalBallotPendingTag

/-! A positive empty test with a retained one. The same physical
sender is used throughout. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Release
open Pending (bit head wait active admissible)
open Meter.Thirteen.Cycle (program slot solo pair)
open Meter.Thirteen (FirstAt)
open Compass.Pulse (Word)
open Flare.Focus.Path (state plus)
set_option Elab.async false

def input (p q c : Bool) : Word := [!p,!q,false,q,c,!p,q,false,false,!c,p]
def current (p q c : Bool) := state program (input p q c)
def halt (p q c : Bool) := Halts CTS.next CTS.halted (CTS.initial program (input p q c))

def first (p q c u : Bool) : CTS.Config program :=
  ⟨⟨1,by decide⟩,[!head p q u] ++ slot (wait p q c) true⟩

def extra (p q c u : Bool) := wait p q c && u
def live (e : Bool) : CTS.Config program := ⟨⟨2,by decide⟩,[true] ++ slot e true⟩
def second (p q c u v : Bool) : CTS.Config program :=
  if Pending.active p q c u v then ⟨⟨2,by decide⟩,[]⟩ else live (extra p q c u)

def expected (p q c u v : Bool) (k : Nat) : CTS.Config program :=
  if k<19 then current p q c k else if k=19 then first p q c u
  else iterateSource CTS.next (second p q c u v) (k-20)

def Covers (p q c u v : Bool) (k : Nat) := k≤20 ∨ Pending.active p q c u v=false

variable {p q c u v : Bool} {k i : Nat}

theorem generated (p q c : Bool) : current p q c 19=first p q c false := by
  cases p <;> cases q <;> cases c <;> rfl

theorem deletion (p q c u : Bool) :
    CTS.next (first p q c u)=second p q c u false := by
  cases p <;> cases q <;> cases c <;> cases u <;> rfl

theorem ordinary (p q c : Bool) (k : Nat) :
    expected p q c false false k=current p q c k := by
  rw [expected]
  split
  · rfl
  split
  · rename_i g;rw [g,generated]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 20≤k by omega)
  rw [Nat.add_sub_cancel_left,←deletion,←generated]
  exact (plus (CTS.initial program (input p q c)) 20 m).symm

private theorem before :
    ∀p q c : Bool,∀k : Fin 19,(current p q c k.val).tape≠[] := by decide +kernel

theorem short (p q c u v : Bool) (l : k<20) :
    ¬CTS.halted (expected p q c u v k) := by
  by_cases z : k<19
  · rw [expected,if_pos z]
    exact before p q c ⟨k,z⟩
  rw [show k=19 by omega,expected,if_neg (by decide),if_pos rfl]
  simp [CTS.halted,first]

theorem done (h : Pending.active p q c u v=true) :
    FirstAt (fun k => CTS.halted (expected p q c u v k)) 20 := by
  refine ⟨?_,fun _ => short _ _ _ _ _⟩
  dsimp only
  rw [expected,if_neg (by decide),if_neg (by decide),second,if_pos h]
  rfl

theorem cycle (h : Pending.active p q c u v=false) (i : Nat) :
    (expected p q c u v (26+3*i)).tape=solo ∧
    (expected p q c u v (27+3*i)).tape=pair ∧
    (expected p q c u v (28+3*i)).tape=solo := by
  have branch (j : Nat) :
      expected p q c u v (26+j)=Meter.Thirteen.Cycle.current (false,false) (8+j) := by
    rw [expected,if_neg (by omega),if_neg (by omega),second,h,if_neg (by decide),
      show 26+j-20=6+j by omega, Meter.Thirteen.Cycle.current,state,plus,plus]
    cases extra p q c u <;> rfl
  rw [show 27+3*i=26+(3*i+1) by omega,show 28+3*i=26+(3*i+2) by omega,
    branch,branch,branch,←Nat.add_assoc,←Nat.add_assoc]
  exact Meter.Thirteen.Cycle.cycle (by decide) i

theorem endless (h : Pending.active p q c u v=false) (k : Nat) :
    ¬CTS.halted (expected p q c u v k) := by
  by_cases l : k<20
  · exact short _ _ _ _ _ l
  by_cases z : k<26
  · rw [expected,if_neg (by omega),if_neg (by omega),second,h,if_neg (by decide)]
    have t : ∀e : Bool,∀i : Fin 6,(iterateSource CTS.next (live e) i.val).tape≠[] :=
      by decide +kernel
    exact t _ ⟨k-20,by omega⟩
  let i := (k-26)/3
  obtain ⟨a,b,d⟩ := cycle h i
  unfold CTS.halted
  rcases show k=26+3*i ∨ k=27+3*i ∨ k=28+3*i by unfold i;omega with j|j|j
  · rw [j,a];decide
  · rw [j,b];decide
  rw [j,d];decide

theorem outcome (p q c : Bool) : halt p q c ↔ (!(p && q || c))=true := by
  have z : Pending.active p q c false false=(!(p && q || c)) := by
    cases p <;> cases q <;> cases c <;> rfl
  rw [←z]
  cases a : Pending.active p q c false false with
  | true =>
    have h := (done a).1
    dsimp only at h
    rw [ordinary] at h
    exact iff_of_true ⟨_,h⟩ rfl
  | false =>
    exact iff_of_false (fun ⟨k,h⟩ => endless a k (by rw [ordinary];exact h)) (by decide)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Release
