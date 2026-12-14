import Rule30.TransitRippleProgram

/-!
The raw instruction is fixed by the choice of base word alone. In
particular the low input and the upper word are not arguments of
the transition table. The same operation applies on every visit.
-/
namespace Rule30.Transit.Ripple
open Ruler (frame)
open Arithmetic (Tape)

def opcode (q : Low) := Lag.advance (start q).line

namespace State
variable (s : State)

theorem later (k t : Nat) : (s.iter k).line t=s.line (k+t) := by
  funext j
  have e : (s.iter k).q.site j=s.q.site j := by
    match j with
    | 0 | 1 | 2 => rfl
    | i+3 => rw [Low.site,Low.site,s.sites]
  rw [line,line,← s.forever,Nat.mul_add,Ruler.add,e]

/-- Two equal transition tables on every visited prefix induce
the same action on all input tapes, including infinite ones. -/
theorem stable (k : Nat) : Lag.advance (s.iter k).line=Lag.advance s.line := by
  funext w j
  obtain ⟨t,_,a⟩ := (s.iter k).all (j+1) w
  have h := a 0
  simp only [Nat.mul_zero,Nat.add_zero] at h
  have b := (Lag.advance.unit (s.iter k).line).preserve h j (by omega)
  have c := (Lag.advance.unit s.line).preserve h j (by omega)
  rw [← b,← c,(s.iter k).program,s.later,s.later,s.program,Nat.add_assoc k t]

theorem fixed : Lag.advance s.line=opcode s.q := by
  have e : s.iter s.q.wait=(start s.q).iter (8*s.y) := by
    have a := s.first 0
    rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero] at a
    rw [a,cycle,start]
    simp
  rw [← s.stable s.q.wait,e,stable,opcode]

theorem instruction (k : Nat) : opcode s.q (s.line k)=s.line (k+1) := by
  rw [← s.fixed,s.program]

end State
end Rule30.Transit.Ripple
