import Rule30.ForwardLoomRecallSource

/-! Exact empty command on the vacant branch. On the populated
branch there is a real issue every fourth command forever. -/
namespace Rule30.ForwardLoom.Recall
open Seam

theorem loss (s : State) (t : Nat) : s.tape.length≤t+(after s t).tape.length := by
  induction t generalizing s with
  | zero => simp [after,iterateSource]
  | succ t ih =>
    have k : s.tape.length≤1+(CTS.next s).tape.length := by
      obtain ⟨p,_|⟨b,w⟩⟩ := s
      · simp
      cases b <;> simp [CTS.next] <;> omega
    have g := ih (CTS.next s)
    change s.tape.length≤t+1+(after (CTS.next s) t).tape.length
    omega

theorem active (s : State) (t : Nat) (a : t<s.tape.length) : ¬CTS.halted (after s t) := by
  have g := loss s t
  intro h
  rw [show (after s t).tape=[] from h,List.length_nil] at g
  omega

variable {u : Word} {n : Nat} {q : Bool} (h : Prefix u q n)
include h

theorem earlier (t : Nat) (a : t<entryTime u n) : ¬CTS.halted (after (beginAt u) t) := by
  by_cases z : t<4*u.length
  · apply active
    exact (amount u).symm ▸ z
  unfold entryTime at a
  rw [show t=4*u.length+(t-4*u.length) by omega,combine,firstPass]
  apply active
  change _<(train u++pile 0).length
  rw [pile,List.append_nil,length h]
  omega

omit h

theorem exhausted (a : Prefix u q 0) :
    CTS.halted (after (beginAt u) (6*u.length)) ∧
      ∀t<6*u.length,¬CTS.halted (after (beginAt u) t) := by
  rw [show 6*u.length=entryTime u 0 by unfold entryTime;omega,pending a]
  exact ⟨rfl,earlier a⟩

theorem live (a : Prefix u false (n+1)) (k : Nat) :
    issued (after (beginAt u) (entryTime u (n+1)+(4*k+3)))=loop := by
  rw [combine,pending a]
  exact (tail_command n k).2

theorem stopped {s : State} (a : CTS.halted s) (n : Nat) : after s n=s := by
  obtain ⟨q,w⟩ := s
  change w=[] at a
  subst w
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem survives (a : Prefix u false (n+1)) :
    ¬ Halts CTS.next CTS.halted (beginAt u) := by
  rintro ⟨t,e⟩
  change CTS.halted (after (beginAt u) t) at e
  have l := live a t
  generalize entryTime u (n+1)=m at l
  rw [show m+(4*t+3)=t+(m+3*t+3) by omega,combine,stopped e,issued,
    show (after (beginAt u) t).tape=[] from e] at l
  contradiction

end Rule30.ForwardLoom.Recall
