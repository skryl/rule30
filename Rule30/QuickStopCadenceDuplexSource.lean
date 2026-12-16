import Rule30.QuickStopCadenceDuplexBoard

/-! The first two commands produce a literal singleton on inputs 10 and 01. Every commanded transition takes a positive integer number of beats. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Duplex

def commands (a b : Bool) := if a then if b then 5 else 3 else 2
def empty (a b : Bool) := if a then if b then 99 else 55 else 22

theorem stopped {a b : Bool} (h : a=true ∨ b=false) :
    before (start a b) (commands a b) ∧
    CTS.halted (iterateSource CTS.next (start a b) (commands a b)) ∧
    date (board a b) 53 (commands a b)=empty a b := by
  have m : ∀ a b : Bool,∀ n : Fin (commands a b),
      (iterateSource CTS.next (start a b) n.val).tape≠[] := by decide +kernel
  refine ⟨fun j l => m _ _ ⟨j,l⟩,?_,?_⟩
  · cases a <;> cases b <;> first | rfl | simp at h
  rw [schedule_eq]
  cases a <;> cases b <;> first | decide +kernel | simp at h

def live (p : Phase) : Cfg := ⟨p,if p=0 then [false,true] else [true]⟩
def rotate (p : Phase) : Phase := ⟨(p.val+1)%3,by omega⟩

theorem ongoing (p : Phase) :
    ¬CTS.halted (live p) ∧ CTS.next (live p)=live (rotate p) := by
  have q : ∀ p : Phase,(live p).tape≠[] ∧
      Matches (CTS.next (live p)) (live (rotate p)) := by decide +kernel
  exact ⟨(q p).1,eq_cfg (q p).2⟩

theorem never (p : Phase) (n : Nat) :
    ¬CTS.halted (iterateSource CTS.next (live p) n) := by
  induction n generalizing p with
  | zero => exact (ongoing p).1
  | succ n ih => rw [iterateSource,(ongoing p).2];exact ih _

theorem halts (a b : Bool) : Halts CTS.next CTS.halted (start a b) ↔ a=true ∨ b=false := by
  constructor
  · rintro ⟨n,h⟩
    cases a <;> cases b <;> simp
    exact never 0 n h
  intro h
  exact ⟨_,(stopped h).2.1⟩

theorem aligned (a b : Bool) (n : Nat) : date (board a b) 53 n%11=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [date,width];omega

theorem pairTimes : ∀ a b : Bool,
    date (board a b) 53 1=11 ∧ date (board a b) 53 2=(if b then 44 else 22) := by
  intro a b
  rw [schedule_eq,schedule_eq]
  cases a <;> cases b <;> decide +kernel

theorem generated (b : Bool) :
    let x := board (!b) b
    let t := if b then 44 else 22
    append (contact x 53 (if b then 11 else 0))=[b] ∧
    decode (contact x 53 t)=singleton b ∧
    run x t (53+↑t)=b := by
  dsimp only
  rw [reads,reads,show run (board (!b) b) (if b then 44 else 22)
      (53+↑(if b then 44 else 22:Nat))=(contact (board (!b) b) 53
      (if b then 44 else 22)).C from rfl,reads]
  refine ⟨?_,eq_cfg ?_,?_⟩ <;> cases b <;> decide +kernel

end Rule30.Quick.Stop.Free.Port.Cadence.Duplex
