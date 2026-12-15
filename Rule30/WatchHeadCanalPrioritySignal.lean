import Rule30.WatchHeadCanalPriorityClock

/-! On either early success the signal ignores both the later
input bit and a diagnostic edit at its address. The delayed
signal requires the later input bit still to be high at its
own Queue inspection. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Priority

def after (n : Nat) (a b v : Bool) := trial (run (board n a b) 54) (site n+103) v
def delay (a : Bool) := if a then 243 else 529

private def bit (b v : Bool) (z : Nat) := if b=v then z else z ^^^ 2^102

private def endpoint (a b v : Bool) (t z : Nat) :=
  if a || (b && v) then inspect sends (delay a) t (bit b v z)
  else inspect sleeps 479 t (bit b v z)

set_option Elab.async false
set_option maxRecDepth 15000 in
set_option maxHeartbeats 12000000 in
private theorem tested : ∀ a b v : Bool,
    inspect (endpoint a b v) 54 0 (fuel (tape a b))=true := by decide +kernel

variable (n : Nat) (a b v : Bool)

theorem before : trace (board n a b) (site n) 0 54 :=
  (inspected (tested a b false) (site n)).1

theorem actual : run (board n a b) 54=after n a b b := by
  have h := identity (run (board n a b) 54) (site n+103)
  rw [(pin n a b).2] at h
  exact h.symm

private theorem switched :
    ∃ z, after n a b v=lay (site n) 54 z ∧
      (if a || (b && v) then inspect sends (delay a) 54 z else inspect sleeps 479 54 z)=true := by
  obtain ⟨_,z,h,e⟩ := inspected (tested a b v) (site n)
  refine ⟨bit b v z,?_,h⟩
  change run (board n a b) 54=lay (site n) 54 z at e
  by_cases q : b=v
  · subst v
    rw [←actual,bit,if_pos rfl,e]
  have f : after n a b v=flip (run (board n a b) 54) (site n+103) := by
    rw [after,flip,(pin n a b).2,Bool.eq_not_of_ne (Ne.symm q)]
  rw [f,e,bit,if_neg q,show site n+103=site n+1+↑(102:Nat) by omega,complement]

theorem emit (h : (a || (b && v))=true) (i : Nat) :
    First (after n a b v) (site n-41*↑i) (delay a+129*i) ∧
    Pulse (run (after n a b v) (delay a+129*i)) (site n-41*↑i) := by
  obtain ⟨z,e,q⟩ := switched n a b v
  rw [if_pos h] at q
  rw [e]
  exact deliver (signal q _).1 (signal q _).2 _

theorem silence (h : (a || (b && v))=false) : Off (after n a b v) (site n) := by
  obtain ⟨z,e,q⟩ := switched n a b v
  rw [h,if_neg (by decide)] at q
  rw [e]
  exact silent q _

theorem trialVerdict :
    Watched.alarm.eventually (after n a b v) ↔ a=true ∨ (b=true ∧ v=true) := by
  rw [←Bool.and_eq_true,←Bool.or_eq_true]
  cases e : a || (b && v)
  · exact iff_of_false (absent (silence n a b v e)) (by decide)
  exact ⟨fun _ => rfl,fun _ => ⟨_,(fires (emit n a b v e n).1).1⟩⟩

theorem first (h : a=true ∨ b=true) (i : Nat) :
    First (board n a b) (site n-41*↑i) (54+delay a+129*i) := by
  have u := (emit n a b b (by simpa using h) i).1
  rw [Nat.add_assoc]
  refine ⟨by rw [run_add,actual];exact u.1,?_⟩
  intro t l
  by_cases e : t<54
  · exact (before n a b).dark _ _ e
  rw [show t=54+(t-54) by omega,run_add,actual]
  exact u.2 _ (by omega)

theorem negative : Off (board n false false) (site n) := by
  apply (before n false false).off
  rw [actual]
  exact silence n false false false rfl

theorem decision : Watched.alarm.eventually (board n a b) ↔ a=true ∨ b=true := by
  refine ⟨?_,fun h => ⟨_,(fires (first n a b h n)).1⟩⟩
  intro h
  cases a
  · cases b
    · exact False.elim (absent (negative n) h)
    exact .inr rfl
  exact .inl rfl

theorem exact : Watched.alarm.eventually ((code n).row (tape a b)) ↔
    Halts CTS.next goal.marked (source a b) := by rw [placed,decision,target]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Priority
