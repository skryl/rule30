import Rule30.CanalBallotJunctionLogic

/-! A fixed cyclic-tag table on eight words. The generated tape at
command 19 has one or two bits. Its pending slot changes the outcome
of deleting a one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Pending
open Meter.Thirteen.Cycle (program slot solo pair)
open Meter.Thirteen (FirstAt)
open Compass.Pulse (Word)
open Flare.Focus.Path (state plus)
set_option Elab.async false

def input (p q c : Bool) : Word :=
  [c,!q,false,p,q,false,!c,false,false,!p,c,false,!c]
def current (p q c : Bool) := state program (input p q c)
def halt (p q c : Bool) := Halts CTS.next CTS.halted (CTS.initial program (input p q c))

def bit (p q : Bool) := !(p && q)
def wait (p q c : Bool) := bit p q && c
def head (p q u : Bool) := bit p q ^^ u
def active (p q c u v : Bool) := (head p q u && !wait p q c) ^^ v
def admissible (u v : Bool) := !(u && v)

def first (p q c u : Bool) : CTS.Config program :=
  ⟨⟨1,by decide⟩,[head p q u] ++ slot (wait p q c) false⟩

def second (p q c u v : Bool) : CTS.Config program :=
  ⟨⟨2,by decide⟩,if active p q c u v then solo
    else if wait p q c then [false] ++ slot (head p q u) true else []⟩

def expected (p q c u v : Bool) (k : Nat) : CTS.Config program :=
  if k<19 then current p q c k else if k=19 then first p q c u
  else iterateSource CTS.next (second p q c u v) (k-20)

def limit (p q c u : Bool) := if wait p q c then (if head p q u then 23 else 21) else 20
def Covers (p q c u v : Bool) (k : Nat) := k≤limit p q c u ∨ active p q c u v=true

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

theorem small (p q c u : Bool) : 20≤limit p q c u ∧ limit p q c u≤23 := by
  unfold limit
  repeat' first | omega | split

private theorem before :
    ∀p q c : Bool,∀k : Fin 19,(current p q c k.val).tape≠[] := by decide +kernel

theorem short (p q c u v : Bool) (l : k<20) :
    ¬CTS.halted (expected p q c u v k) := by
  by_cases z : k<19
  · rw [expected,if_pos z]
    exact before p q c ⟨k,z⟩
  rw [show k=19 by omega,expected,if_neg (by decide),if_pos rfl]
  simp [CTS.halted,first]

theorem done (h : active p q c u v=false) :
    FirstAt (fun k => CTS.halted (expected p q c u v k)) (limit p q c u) := by
  have low (k : Nat) (a : 20≤k) :
      expected p q c u v k =
      iterateSource CTS.next (⟨⟨2,by decide⟩,
        if wait p q c then [false] ++ slot (head p q u) true else []⟩ : CTS.Config program)
        (k-20) := by
    rw [expected,if_neg (by omega),if_neg (by omega),second,h,if_neg (by decide)]
  have w := small p q c u
  constructor
  · dsimp only
    rw [low _ w.1,limit]
    cases wait p q c <;> cases head p q u <;> rfl
  intro k a
  by_cases l : k<20
  · exact short _ _ _ _ _ l
  dsimp only
  rw [low _ (by omega)]
  unfold limit at a
  cases g : wait p q c <;> rw [g] at a
  · simp at a;omega
  cases j : head p q u <;> rw [j] at a <;> simp at a
  · rw [show k=20 by omega];unfold CTS.halted;decide
  rcases show k=20 ∨ k=21 ∨ k=22 by omega with r|r|r <;> rw [r] <;> unfold CTS.halted <;> decide

theorem cycle (h : active p q c u v=true) (i : Nat) :
    (expected p q c u v (20+3*i)).tape=solo ∧
    (expected p q c u v (21+3*i)).tape=pair ∧
    (expected p q c u v (22+3*i)).tape=solo := by
  have branch (k : Nat) (a : 20≤k) :
      expected p q c u v k=Meter.Thirteen.Cycle.current (false,false) (8+(k-20)) := by
    rw [expected,if_neg (by omega),if_neg (by omega),second,if_pos h,
      Meter.Thirteen.Cycle.current,state,plus]
    rfl
  rw [branch _ (by omega),branch _ (by omega),branch _ (by omega),
    show 8+(20+3*i-20)=Meter.Thirteen.Cycle.turn i by unfold Meter.Thirteen.Cycle.turn;omega,
    show 8+(21+3*i-20)=Meter.Thirteen.Cycle.turn i+1 by unfold Meter.Thirteen.Cycle.turn;omega,
    show 8+(22+3*i-20)=Meter.Thirteen.Cycle.turn i+2 by unfold Meter.Thirteen.Cycle.turn;omega]
  exact Meter.Thirteen.Cycle.cycle (by decide) i

theorem endless (h : active p q c u v=true) (k : Nat) :
    ¬CTS.halted (expected p q c u v k) := by
  by_cases l : k<20
  · exact short _ _ _ _ _ l
  let i := (k-20)/3
  obtain ⟨a,b,d⟩ := cycle h i
  unfold CTS.halted
  rcases show k=20+3*i ∨ k=21+3*i ∨ k=22+3*i by unfold i;omega with z|z|z
  · rw [z,a];decide
  · rw [z,b];decide
  rw [z,d];decide

theorem outcome (p q c : Bool) : halt p q c ↔ (p && q || c)=true := by
  have z : active p q c false false=(!(p && q || c)) := by
    cases p <;> cases q <;> cases c <;> rfl
  cases a : active p q c false false with
  | false =>
    have h := (done a).1
    dsimp only at h
    rw [ordinary] at h
    exact iff_of_true ⟨_,h⟩ (by rw [z,Bool.not_eq_false'] at a;exact a)
  | true =>
    rw [←Bool.not_eq_false',←z,a]
    exact iff_of_false (fun ⟨k,h⟩ => endless a k (by rw [ordinary];exact h)) (by decide)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Pending
