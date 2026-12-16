import Rule30.DoubleRelayBobbinTrackHeddlePriorityUse

/-! Sliding eight-tick words distinguish all three modes, even without
a clock. The rising mode identifies the earliest low input. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Priority
open Settle (Stage reg)
set_option Elab.async false

/-- In increasing tick order the words are 01001111, 01000100 and
11111111, respectively. -/
def heard (x : Row) (s : Stage) (t : Nat) :=
  ∀i : Fin 8, run x (t+i.val) 2=(reg s).testBit (2+i.val)

private def join (a b : Stage) (i : Nat) :=
  if i<11 then (reg a).testBit i else (reg b).testBit (i-11)

set_option maxHeartbeats 2000000 in
private theorem checked (a b c : Stage) : ∀j : Fin 11,
    (∀i : Fin 8, join a b (j.val+i.val)=(reg c).testBit (2+i.val)) ↔ j.val=2 ∧ a=c := by
  cases a <;> cases b <;> cases c <;> decide +kernel

/-- The sensor recognizes every concatenation, including all
overlaps at block boundaries. -/
theorem detect {x : Row} {s : Nat → Stage}
    (f : ∀n t, t<11 → run x (11*n+t) 2=(reg (s n)).testBit t)
    (c : Stage) (t : Nat) : heard x c t ↔ t%11=2 ∧ s (t/11)=c := by
  let n := t/11
  let j := t%11
  have e : t=11*n+j := by unfold j n;omega
  have d : j<11 := by unfold j;omega
  have q (i : Fin 8) : run x (t+i.val) 2=join (s n) (s (n+1)) (j+i.val) := by
    by_cases h : j+i.val<11
    · rw [show t+i.val=11*n+(j+i.val) by omega,f _ _ h,join,if_pos h]
    rw [show t+i.val=11*(n+1)+(j+i.val-11) by omega,f _ _ (by omega),join,if_neg h]
  unfold heard
  simp only [q]
  exact checked _ _ _ ⟨j,d⟩

theorem heard_iff (east : Row) (v : Data) (s : Stage) (t : Nat) :
    heard (board east v) s t ↔ t%11=2 ∧ mode v (t/11)=s :=
  detect (partialTrace east v) s t

theorem rise (east : Row) (v : Data) (t : Nat) :
    heard (board east v) .rise t ↔ ∃ j, Live v j ∧ v j=false ∧ t=11*turn j+2 := by
  rw [heard_iff]
  constructor
  · rintro ⟨a,g⟩
    rw [mode] at g
    split at g
    · contradiction
    next u =>
      split at g
      · next p =>
        obtain ⟨j,h,b,d⟩ := p
        have e := mt (first h b (t/11)).mpr u
        exact ⟨j,h,b,by omega⟩
      contradiction
  rintro ⟨j,h,b,rfl⟩
  rw [mode,if_neg (mt (first h b _).mp (by omega)),
    if_pos ((first h b _).mpr (by omega))]
  exact ⟨by omega,rfl⟩

theorem repeated (east : Row) (v : Data) (t : Nat) :
    heard (board east v) .held t ↔ t%11=2 ∧ Fire v (t/11) := by
  rw [heard_iff,mode]
  by_cases h : Fire v (t/11)
  · simp [h]
  simp [h]
  split <;> simp

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Priority
