import Rule30.WatchHeadCanalCommonClock

/-! On either input, setting the live tap low at the common
inspection launches a packet at precisely the same time. High
enters the permanent silent set. Two of the four cases are
unmodified trajectories. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Common
open Packet

def after (n : Nat) (a v : Bool) := trial (run (board n a) 54) (site n+92) v

private def bit (a v : Bool) (z : Nat) := if a=v then z ^^^ 2^91 else z

private def endpoint (a v : Bool) (t z : Nat) :=
  if v then inspect sleeps 622 t (bit a v z) else inspect sends 451 t (bit a v z)

set_option Elab.async false
set_option maxRecDepth 15000 in
set_option maxHeartbeats 9000000 in
private theorem tested : ∀ a v : Bool,
    inspect (endpoint a v) 54 0 (fuel (tape a))=true := by decide +kernel

variable (n : Nat) (a v : Bool)

theorem before : trace (board n a) (site n) 0 54 := (inspected (tested a false) (site n)).1

private theorem switched :
    ∃ z, after n a v=lay (site n) 54 z ∧
      (if v then inspect sleeps 622 54 z else inspect sends 451 54 z)=true := by
  obtain ⟨_,z,h,e⟩ := inspected (tested a v) (site n)
  refine ⟨bit a v z,?_,h⟩
  change run (board n a) 54=lay (site n) 54 z at e
  by_cases q : a=v
  · subst v
    have f : after n a a=flip (run (board n a) 54) (site n+92) := by
      rw [after,flip,pin,Bool.not_not]
    rw [f,e,bit,if_pos rfl,show site n+92=site n+1+↑(91:Nat) by omega,complement]
  have f : v=(!a) := by cases a <;> cases v <;> simp_all
  rw [after,bit,if_neg q,f,←pin n a,identity,e]

theorem emit : trace (after n a false) (site n) 54 451 ∧
    Pulse (run (after n a false) 451) (site n) := by
  obtain ⟨z,e,h⟩ := switched n a false
  rw [e]
  exact signal h _

theorem silence : Off (after n a true) (site n) := by
  obtain ⟨z,e,h⟩ := switched n a true
  rw [e]
  exact silent h _

theorem each (i : Nat) :
    First (after n a false) (site n-41*↑i) (451+129*i) ∧
      Pulse (run (after n a false) (451+129*i)) (site n-41*↑i) :=
  deliver (emit n a).1 (emit n a).2 _

theorem trialVerdict :
    Watched.alarm.eventually (after n a v) ↔ v=false := by
  cases v
  · exact ⟨fun _ => rfl,fun _ => ⟨_,(fires (each n a n).1).1⟩⟩
  exact iff_of_false (absent (silence n a)) (by decide)

theorem actual : run (board n a) 54=after n a (!a) := by
  rw [after,←pin n a,identity]

theorem first (i : Nat) : First (board n true) (site n-41*↑i) (505+129*i) := by
  have u := (each n true i).1
  rw [show 505+129*i=54+(451+129*i) by omega]
  refine ⟨by rw [run_add,actual];exact u.1,?_⟩
  intro t l
  by_cases e : t<54
  · exact (before n true).dark _ _ e
  rw [show t=54+(t-54) by omega,run_add,actual]
  exact u.2 _ (by omega)

theorem negative : Off (board n false) (site n) := by
  apply (before n false).off
  rw [actual]
  exact silence n false

theorem decision : Watched.alarm.eventually ((code n).row (tape a)) ↔ a=true := by
  rw [placed]
  cases a
  · exact iff_of_false (absent (negative n)) (by decide)
  exact ⟨fun _ => rfl,fun _ => ⟨_,(fires (first n n)).1⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Common
