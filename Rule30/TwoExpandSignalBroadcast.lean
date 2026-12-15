import Rule30.TwoExpandSignalVerdict

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

namespace Stop

def chain (s : Switch) : Scripted → Tape
  | [] => landing s
  | a::r => (cmd a).load (chain s r)

theorem rear (s : Switch) (r : Scripted) :
    ∃ a y, chain s r=(cmd (peek r)).load ((cmd a).load y) := by
  match r with
  | [] => exact ⟨s.first,(cmd (endpoint s.last)).load destination,rfl⟩
  | [_] => exact ⟨.hold,s.tape,rfl⟩
  | _::a::r => exact ⟨a,chain s r,rfl⟩

def time (s : Switch) (r : Scripted) := elapsed r+179+s.time

theorem broadcast (s : Switch) (r : Scripted) (h : Live x 0 b (chain s r)) (t : Nat) :
    (alarm.fires (run x t) ↔ Hit r b t) ∧
    (bell.fires (run x t) ↔ Rings (s.value (result r b)) (time s r) t) := by
  induction r generalizing b x t with
  | nil =>
    have q := land s h t
    exact ⟨iff_false_intro q.1,q.2⟩
  | cons a r ih =>
    have z : time s (a::r)=(cmd a).ticks+time s r := by unfold time;rw [elapsed];omega
    rw [Hit,result,z]
    by_cases l : t<(cmd a).ticks
    · obtain ⟨d,y,e⟩ := rear s r
      rw [chain,e] at h
      rw [pulse (a:=a) (d:=peek r) (c:=d) (y:=y) h t l,
        or_iff_left (by rintro ⟨i,u,_⟩;omega)]
      exact ⟨Iff.rfl,iff_of_false (quiet (a:=a) (d:=peek r) (c:=d) (y:=y) h t l)
        (fun u => by have := u.1;omega)⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
    have e : 0<(cmd a).ticks := by cases a <;> decide
    rw [chain] at h
    obtain ⟨q,g⟩ := ih h.next i
    rw [run_add,q,g,or_iff_right (by rintro ⟨u,_⟩;omega)]
    simp [Rings,show (cmd a).ticks+i-((cmd a).ticks+time s r)=i-time s r by omega]

theorem delivered (s : Switch) (r : Scripted) (h : Live x 0 b (chain s r)) :
    Live (run x (elapsed r)) 0 (result r b) (landing s) := by
  induction r generalizing b x with
  | nil => exact h
  | cons a r ih =>
    rw [chain] at h
    rw [result,elapsed,run_add]
    exact ih h.next

end Stop

end Rule30.Two.Expand.Signal
