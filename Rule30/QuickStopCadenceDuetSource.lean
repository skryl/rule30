import Rule30.QuickStopCadenceDuetBoard

/-! The first empty tape occurs at beat two, three or six. Input 01 runs forever. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Duet

def commands (a b : Bool) := if a then if b then 6 else 3 else 2
def empty (a b : Bool) := if a then if b then 66 else 33 else 22

theorem stopped {a b : Bool} (h : a=true ∨ b=false) :
    before (start a b) (commands a b) ∧
    CTS.halted (iterateSource CTS.next (start a b) (commands a b)) ∧
    11*commands a b=empty a b := by
  have m : ∀ a b : Bool,∀ n : Fin (commands a b),
      (iterateSource CTS.next (start a b) n.val).tape≠[] := by decide +kernel
  refine ⟨fun j l => m _ _ ⟨j,l⟩,?_,?_⟩
  · cases a <;> cases b <;> first | rfl | simp at h
  cases a <;> cases b <;> first | decide +kernel | simp at h

def live (p : Phase) : Cfg := ⟨p,if p=0 then [false,true] else [true]⟩
def rotate (p : Phase) : Phase := ⟨(p.val+1)%2,by omega⟩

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

end Rule30.Quick.Stop.Free.Port.Cadence.Duet
