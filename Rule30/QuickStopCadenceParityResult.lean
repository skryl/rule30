import Rule30.QuickStopCadenceParityContact

/-! Equal bits halt after either two or twelve commands. Unequal bits run forever. No input-dependent support or edits enter the orbit. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Parity

variable {a b : Bool}

theorem halt (b : Bool) : ended (start b b) (if b then 12 else 2) := by
  have r : ∀ b : Bool,∀ n : Fin (if b then 12 else 2),
      (source b b n.val).tape≠[] := by decide +kernel
  exact ⟨fun j v => r b ⟨j,v⟩,by cases b <;> rfl⟩

theorem recurringTape (h : a≠b) (n : Nat) :
    source a b (5+n)=cycle ⟨(5+n)%3,by omega⟩ := by
  induction n with
  | zero => cases a <;> cases b <;> first | contradiction | rfl
  | succ n ih =>
    conv => lhs;rw [←Nat.add_assoc,source,advanceState]
    unfold source at ih
    rw [ih,(running _).2]
    apply congrArg cycle
    apply Fin.ext
    change ((5+n)%3+1)%3=(5+n+1)%3
    omega

theorem never (h : a≠b) : ¬Halts CTS.next CTS.halted (start a b) := by
  rintro ⟨i,v⟩
  by_cases q : i<5
  · have r : ∀ a b : Bool,a≠b → ∀ n : Fin 5,
        (source a b n.val).tape≠[] := by decide +kernel
    exact r a b h ⟨i,q⟩ v
  obtain ⟨j,rfl⟩ : ∃j,i=5+j := ⟨i-5,by omega⟩
  change CTS.halted (source a b (5+j)) at v
  rw [recurringTape h] at v
  exact (running _).1 v

theorem termination (b : Bool) :
    let t := if b then 153 else 43
    (∀ s<t,run (board b b) s 3=idle s) ∧
    (run (board b b) t 3=true ∧ idle t=false) ∧
    (∀ s,reports (board b b) s ↔ s=t) ∧
    (∀ s,t≤s → ∃ d,d<34 ∧ run (board b b) (s+d) 3≠run (board b b) (s+d+11) 3) := by
  have g := (load b b).breakAt (halt b)
  cases b <;> exact g

theorem continuous (h : a≠b) :
    (∀ t,run (board a b) t 3=idle t) ∧ ∀ t,¬reports (board a b) t :=
  (load a b).forever (never h)

theorem exact (a b : Bool) :
    ((∃ t,reports (board a b) t) ↔ Halts CTS.next CTS.halted (start a b)) ∧
    (Halts CTS.next CTS.halted (start a b) ↔ a=b) := by
  refine ⟨(load a b).report,?_⟩
  constructor
  · intro q
    exact Classical.byContradiction (fun y => never y q)
  rintro rfl
  exact ⟨_,(halt a).2⟩

end Rule30.Quick.Stop.Free.Port.Cadence.Parity
